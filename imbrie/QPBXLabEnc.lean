import imbrie.QPBXFlowWin
import imbrie.QPBXM3W
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXWO3

/-! # QPBXLabEnc · the two-pass, orientation-aware encoder `toTermO` (package C9' LAB-RUN, design)

Round of 2026-12-08, package **C9' LAB-RUN**; work order `BX_workorder7_lab.md`.

**Why a new encoder.** `toTermC` (`QPBXW3.flC`) threads ONE running label `zr` through the term and,
at every labeled slot with sites `W` and pair `(z, z′)`, adjusts it to `z` on `W` (entry port), runs
the child, adjusts to `z′` (exit port) and reads the node's rows as `(zl, zr) = (entry, exit)`. On
the T2A machine a node's rows always read `(zr at entry, zr at row time)` (`swap`/`copyLR` after
`copyRL` are no-ops: `copyRL_swap`, `copyRL_copyLR` below). So a nested shell whose pair follows the
ADJOINT branch of `antisym` (its entry label is the threading's exit label) costs two adjustments of
its whole charge, at every nesting level (`QPBXFlowCex`: `2d − 1` window bits on a chain of depth `d`,
against `1`). Under stage nesting this is about the charge hull of every exposed colleague, once per
stage: the window bits of `toTermC` themselves grow per stage, not only the bound `labHull`.

**The encoder `toTermO`.** Two passes over the same tree.
* **Pass 1** (`flO … |>.1`): as `flC`, but at each labeled slot an orientation `o = adjO r W T T′` is
  chosen greedily (adjoint iff adjusting to `z′` is cheaper than to `z`). A forward slot adjusts to
  `(z, z′)` and carries its rows; an adjoint slot adjusts to `(z′, z)` (the threading's own
  orientation), carries NO rows, and is marked by the empty port `mkO = port 1 []` (no machine effect,
  `0` window bits; `portOf` never produces it, so the code still records the orientation).
* **Pass 2** (`revL (flO … |>.2.1)`): the same tree with the rows of the ADJOINT slots, reversed
  (`revF`: kids in reverse order, offsets unchanged). Ports are XORs, so the reversed tree replays pass
  1 backwards: a node is entered with pass 1's exit label and left with its entry label, i.e. an
  adjoint slot reads `(z, z′)`.
* A word's colleague slots are ordered by (anchor, slot index) (`idxLe`; the WEIGHT round's
  requirement, `BX_workorder6_weight.md`), not by (anchor, code): one encoder change for both rounds.
* The code is `node 0 word (pass1 ++ revL pass2) []`; its rows are a PERMUTATION of `keptRowsOf`
  (REC-O, frozen in `QPBXLabAsm`), every flow is word-only (`wordFlow_toTermO`, proved here).

**Window bits.** `win_toTermO`: the window bits of `toTermO τ` are exactly `2 · labO τ`, where
`labO τ` is the window of pass 1 (the residual adjustments of the orientation-aware threading).
`labO_le_labHull`: `labO ≤ 2 · labHull`, so nothing is lost against the old route at shallow depth.
**The counterexample is repaired** (`toTermO_win_chain`, `toTermO_fixes_cex`): on every chain of
`QPBXFlowCex` with nonvanishing labels (every orientation pattern, every depth) the window of
`toTermO` is `2`, while `toTermC` pays `2d − 1` on the alternating chain. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPT2Cat QPT2Code QPBXT

namespace QPBXLab

/-! ## 0. Machine facts: orientation pre-ops are no-ops after `copyRL` -/

/-- `swap` after `copyRL` does nothing (both labels are equal). -/
theorem copyRL_swap (s : MSt) :
    (QPT2Cat.step .copyRL s).bind (QPT2Cat.step .swap) = QPT2Cat.step .copyRL s := by
  simp [QPT2Cat.step]

/-- `copyLR` after `copyRL` does nothing. -/
theorem copyRL_copyLR (s : MSt) :
    (QPT2Cat.step .copyRL s).bind (QPT2Cat.step .copyLR) = QPT2Cat.step .copyRL s := by
  simp [QPT2Cat.step]

/-! ## 1. Reversal of flows -/

mutual
/-- **The reversed flow**: the kids of every node in reverse order (offsets, kinds, rows unchanged). -/
def revF : Flow → Flow
  | .port d q => .port d q
  | .node d k kids rows => .node d k (revL kids) rows
/-- The reversed list of flows. -/
def revL : List Flow → List Flow
  | [] => []
  | f :: fs => revL fs ++ [revF f]
end

/-- The window bits of a node of any kind are those of its kids. -/
theorem winF_node (d : ℤ) (k : Kind) (kids : List Flow) (rows : List (ℕ × ℤ × ℕ)) :
    QPBXFlow.winF (.node d k kids rows) = QPBXFlow.winL kids := by
  have hr : ((rowOps rows).map wlen).sum = 0 := by
    induction rows with
    | nil => simp [rowOps]
    | cons r rs ih => simpa [rowOps, wlen] using ih
  have hpre : (k.pre.map wlen).sum = 0 := by cases k <;> simp [Kind.pre, wlen]
  have hpost : (k.post.map wlen).sum = 0 := by
    cases k with
    | shell ends =>
        clear hpre
        simp only [Kind.post, List.map_map]
        induction ends with
        | nil => simp
        | cons e es ih => simpa [wlen] using ih
    | _ => simp [Kind.post]
  simp [QPBXFlow.winF, QPBXFlow.winL, QPT2Code.compile, wlen, hr, hpre, hpost]

mutual
theorem winF_revF : ∀ f : Flow, QPBXFlow.winF (revF f) = QPBXFlow.winF f
  | .port d q => rfl
  | .node d k kids rows => by
      rw [revF, winF_node, winF_node]
      exact winL_revL kids
theorem winL_revL : ∀ fs : List Flow, QPBXFlow.winL (revL fs) = QPBXFlow.winL fs
  | [] => rfl
  | f :: fs => by
      rw [revL, QPBXFlow.winL_append, QPBXFlow.winL_cons, QPBXFlow.winL_cons, QPBXFlow.winL_nil,
        winL_revL fs, winF_revF f]
      ring
end

/-! ## 2. The two-pass encoder -/

section Enc
variable {L : ℕ}

/-- **The orientation rule**: adjoint iff adjusting the running label to `T′` on `W` has a smaller
window than adjusting it to `T`. -/
def adjO (r : ℤ → Bool) (W T T' : Finset ℤ) : Bool :=
  decide (QPBXFlow.hullLen (chargeOf r W T') < QPBXFlow.hullLen (chargeOf r W T))

/-- **The orientation marker**: an empty port at offset `1` (never produced by `portOf`). -/
def mkO : Flow := .port 1 []

/-- **One labeled slot, both passes**: entry port to the oriented target, a node with the marker
(adjoint only), the child's flows and the exit port; pass 1 carries the forward rows, pass 2 the
adjoint rows. Returns (pass 1, pass 2, running label). -/
def slotO (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    List Flow × List Flow × (ℤ → Bool) :=
  let o := adjO r W T T'
  let A := if o then T' else T
  let B := if o then T else T'
  let c' := if h : W.Nonempty then W.min' h else c
  let ch1 := chargeOf r W A
  let kr := inner c' (flipSet r ch1)
  let ch2 := chargeOf kr.2.2 W B
  let mk : List Flow := if o then [mkO] else []
  ([portOf c ch1, .node (c' - c) .word (mk ++ kr.1 ++ [portOf c' ch2]) (if o then [] else rows c')],
   [portOf c ch1, .node (c' - c) .word (mk ++ kr.2.1 ++ [portOf c' ch2]) (if o then rows c' else [])],
   flipSet kr.2.2 ch2)

/-- **The spine, both passes** (as `QPBXW3.spine`). -/
def spineO {m : ℕ} (g : Fin m → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (a : Fin m → ℤ) : List (Fin m) → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)
  | [], _, r => ([], [], r)
  | k :: ks, p, r =>
      let x := g k (a k) r
      let y := spineO g a ks (a k) x.2.2
      ([.node (a k - p) .word (x.1 ++ y.1) []], [.node (a k - p) .word (x.2.1 ++ y.2.1) []], y.2.2)

/-- **The colleague order** (WEIGHT round's requirement, `BX_workorder6_weight.md`): by anchor, ties
broken by SLOT INDEX (not by code, as `QPBXW3.keyLe` does). The anchors read only the slot sites,
which the plan fixes, so at one root the order is the same for every labeling; colleagues with equal
anchors can no longer swap their labeled sub-codes, so fibers are not merged across permutations. -/
def idxLe {m : ℕ} (a : Fin m → ℤ) (k k' : Fin m) : Bool :=
  decide (a k < a k') || (decide (a k = a k') && decide (k ≤ k'))

/-- **The two-pass flow of a labeled term** (as `QPBXW3.flC`, slots oriented, colleagues sorted by
anchor then by slot index, and chained). -/
def flO (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) :
    LEx L → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)
  | .opq _, _, r => ([], [], r)
  | .un k S z z' a, c, r =>
      slotO c r (img S) (tgt S z (slotPlus plusAt k)) (tgt S z' (slotPlus plusAt k))
        (fun c' r' => flO plusAt val keep a c' r') (nodeRows plusAt val keep k z z')
  | .word _ S0 z0 z0' a0 m S z z' as, c, r =>
      let x0 := slotO c r (img S0) (tgt S0 z0 (plusAt 0)) (tgt S0 z0' (plusAt 0))
        (fun c' r' => flO plusAt val keep a0 c' r') (fun _ => [])
      let g : Fin m → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool) := fun k c' r' =>
        slotO c' r' (img (S k)) (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
          (fun c'' r'' => flO plusAt val keep (as k) c'' r'') (fun _ => [])
      let a : Fin m → ℤ := fun k =>
        if h : (img (S k)).Nonempty then (img (S k)).min' h else (QPBXW3.anch (as k)).getD c
      let ord := (List.finRange m).mergeSort fun k k' => idxLe a k k'
      let sp := spineO g a ord c x0.2.2
      (x0.1 ++ sp.1, x0.2.1 ++ sp.2.1, sp.2.2)

/-- **The two-pass code of a labeled monomial**: pass 1, then pass 2 reversed, in one word node. -/
def toTermO (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (piv : PX.FH.BirthRec → Bool) (τ : LEx L) : Term :=
  ⟨.node 0 .word ((flO plusAt val keep τ q fun _ => false).1 ++
      revL (flO plusAt val keep τ q fun _ => false).2.1) [], piv⟩

/-- **The new label functional**: the window bits of pass 1 (residual adjustments of the
orientation-aware threading, from the anchor `q` and the plus label). -/
def labO (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (τ : LEx L) : ℕ :=
  QPBXFlow.winL (flO plusAt val keep τ q fun _ => false).1

end Enc

/-! ## 3. WIN-O: the window bits of `toTermO` are `2 · labO` -/

section Win
variable {L : ℕ}

theorem winF_mkO : QPBXFlow.winF mkO = 0 := by
  simp [mkO, QPBXFlow.winF_port]

theorem winL_mk (o : Bool) : QPBXFlow.winL (if o then [mkO] else []) = 0 := by
  cases o <;> simp [QPBXFlow.winL_cons, QPBXFlow.winL_nil, winF_mkO]

/-- **Both passes of a slot have the same window bits**, given that for the child. -/
theorem winL_slotO_eq (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (h : ∀ c r, QPBXFlow.winL (inner c r).2.1 = QPBXFlow.winL (inner c r).1) :
    QPBXFlow.winL (slotO c r W T T' inner rows).2.1 = QPBXFlow.winL (slotO c r W T T' inner rows).1 := by
  unfold slotO
  simp only
  rw [QPBXFlow.winL_cons, QPBXFlow.winL_cons, QPBXFlow.winL_cons, QPBXFlow.winL_cons, winF_node,
    winF_node, QPBXFlow.winL_append, QPBXFlow.winL_append, QPBXFlow.winL_append,
    QPBXFlow.winL_append, h]

theorem winL_spineO_eq {m : ℕ} (g : Fin m → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (a : Fin m → ℤ) (hg : ∀ k c r, QPBXFlow.winL (g k c r).2.1 = QPBXFlow.winL (g k c r).1) :
    ∀ (ord : List (Fin m)) (p : ℤ) (r : ℤ → Bool),
      QPBXFlow.winL (spineO g a ord p r).2.1 = QPBXFlow.winL (spineO g a ord p r).1
  | [], _, _ => rfl
  | k :: ks, p, r => by
      simp only [spineO]
      rw [QPBXFlow.winL_cons, QPBXFlow.winL_cons, winF_node, winF_node, QPBXFlow.winL_append,
        QPBXFlow.winL_append, hg, winL_spineO_eq g a hg ks]

/-- **Both passes have the same window bits**, for every labeled term. -/
theorem winL_flO_eq (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) :
    ∀ (τ : LEx L) (c : ℤ) (r : ℤ → Bool),
      QPBXFlow.winL (flO plusAt val keep τ c r).2.1 = QPBXFlow.winL (flO plusAt val keep τ c r).1
  | .opq _, _, _ => rfl
  | .un k S z z' a, c, r => by
      rw [flO]
      exact winL_slotO_eq _ _ _ _ _ _ _ fun c' r' => winL_flO_eq plusAt val keep a c' r'
  | .word cc S0 z0 z0' a0 m S z z' as, c, r => by
      rw [flO]
      simp only
      rw [QPBXFlow.winL_append, QPBXFlow.winL_append,
        winL_slotO_eq _ _ _ _ _ _ _ fun c' r' => winL_flO_eq plusAt val keep a0 c' r',
        winL_spineO_eq _ _ (fun k c' r' =>
          winL_slotO_eq _ _ _ _ _ _ _ fun c'' r'' => winL_flO_eq plusAt val keep (as k) c'' r'')]

/-- **WIN-O (proved, every labeled term)**: the window bits of `toTermO τ` are `2 · labO τ`. -/
theorem win_toTermO (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) :
    ((QPT2Code.compile (toTermO plusAt val keep q piv τ).flow).map wlen).sum =
      2 * labO plusAt val keep q τ := by
  have h : ((QPT2Code.compile (toTermO plusAt val keep q piv τ).flow).map wlen).sum =
      QPBXFlow.winF (toTermO plusAt val keep q piv τ).flow := rfl
  rw [h, toTermO]
  simp only
  rw [winF_node, QPBXFlow.winL_append, winL_revL, winL_flO_eq, labO]
  ring

/-! ### `labO ≤ 2 · labHull` -/

theorem winL_slotO_le (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (B : ℕ) (hB : ∀ c r, QPBXFlow.winL (inner c r).1 ≤ B) :
    QPBXFlow.winL (slotO c r W T T' inner rows).1 ≤ 2 * QPBXFlow.hullLen W + B := by
  unfold slotO
  simp only
  rw [QPBXFlow.winL_cons, QPBXFlow.winL_cons, QPBXFlow.winL_nil, winF_node, QPBXFlow.winL_append,
    QPBXFlow.winL_append, QPBXFlow.winL_cons, QPBXFlow.winL_nil, winL_mk]
  set o := adjO r W T T'
  have h1 := QPBXFlow.winF_portOf_le c (QPBXFlow.chargeOf_sub r W (if o then T' else T))
  have h3 := hB (if h : W.Nonempty then W.min' h else c)
    (flipSet r (chargeOf r W (if o then T' else T)))
  have h2 := QPBXFlow.winF_portOf_le (if h : W.Nonempty then W.min' h else c)
    (QPBXFlow.chargeOf_sub (inner (if h : W.Nonempty then W.min' h else c)
      (flipSet r (chargeOf r W (if o then T' else T)))).2.2 W (if o then T else T'))
  omega

theorem winL_spineO_le {m : ℕ} (g : Fin m → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (B : Fin m → ℕ) (hB : ∀ k c r, QPBXFlow.winL (g k c r).1 ≤ B k) (a : Fin m → ℤ) :
    ∀ (ord : List (Fin m)) (p : ℤ) (r : ℤ → Bool),
      QPBXFlow.winL (spineO g a ord p r).1 ≤ (ord.map B).sum
  | [], _, _ => by simp [spineO, QPBXFlow.winL_nil]
  | k :: ks, p, r => by
      simp only [spineO, List.map_cons, List.sum_cons]
      rw [QPBXFlow.winL_cons, QPBXFlow.winL_nil, winF_node, QPBXFlow.winL_append]
      have h1 := hB k (a k) r
      have h2 := winL_spineO_le g B hB a ks (a k) (g k (a k) r).2.2
      omega

/-- **Pass 1 costs at most twice the old label mass**, from every cursor and running label. -/
theorem winL_flO_le (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) :
    ∀ (τ : LEx L) (c : ℤ) (r : ℤ → Bool),
      QPBXFlow.winL (flO plusAt val keep τ c r).1 ≤ 2 * QPBXFlow.labHull τ
  | .opq _, c, r => by simp [flO, QPBXFlow.winL_nil]
  | .un k S z z' a, c, r => by
      rw [flO, QPBXFlow.labHull]
      have := winL_slotO_le c r (img S) (tgt S z (slotPlus plusAt k)) (tgt S z' (slotPlus plusAt k))
        (fun c' r' => flO plusAt val keep a c' r') (nodeRows plusAt val keep k z z')
        (2 * QPBXFlow.labHull a) (fun c' r' => winL_flO_le plusAt val keep a c' r')
      omega
  | .word cc S0 z0 z0' a0 m S z z' as, c, r => by
      rw [flO, QPBXFlow.labHull]
      simp only
      rw [QPBXFlow.winL_append]
      have h0 := winL_slotO_le c r (img S0) (tgt S0 z0 (plusAt 0)) (tgt S0 z0' (plusAt 0))
        (fun c' r' => flO plusAt val keep a0 c' r') (fun _ => []) (2 * QPBXFlow.labHull a0)
        (fun c' r' => winL_flO_le plusAt val keep a0 c' r')
      have hsp := winL_spineO_le
        (fun k c' r' => slotO c' r' (img (S k)) (tgt (S k) (z k) (plusAt 0))
          (tgt (S k) (z' k) (plusAt 0)) (fun c'' r'' => flO plusAt val keep (as k) c'' r'')
          (fun _ => []))
        (fun k => 2 * QPBXFlow.hullLen (img (S k)) + 2 * QPBXFlow.labHull (as k))
        (fun k c' r' => winL_slotO_le c' r' _ _ _ _ _ (2 * QPBXFlow.labHull (as k))
          (fun c'' r'' => winL_flO_le plusAt val keep (as k) c'' r''))
      have hperm : ∀ ord : List (Fin m), ord.Perm (List.finRange m) →
          (ord.map fun k => 2 * QPBXFlow.hullLen (img (S k)) + 2 * QPBXFlow.labHull (as k)).sum =
            2 * ∑ k : Fin m, (QPBXFlow.hullLen (img (S k)) + QPBXFlow.labHull (as k)) := by
        intro ord h
        rw [(h.map _).sum_eq, ← Fin.sum_univ_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      refine le_trans (add_le_add h0 (le_trans (hsp _ _ _ _) (le_of_eq (hperm _ ?_)))) ?_
      · exact List.mergeSort_perm _ _
      · omega

/-- **`labO ≤ 2 · labHull`** (the new functional never exceeds the old bound by more than `2`). -/
theorem labO_le_labHull (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (q : ℤ) (τ : LEx L) : labO plusAt val keep q τ ≤ 2 * QPBXFlow.labHull τ :=
  winL_flO_le plusAt val keep τ q _

end Win

/-! ## 4. WORD-O: the two-pass codes are word-only (so CODE, `QPBXM4C.hCodeCount`, applies) -/

section Word
variable {L : ℕ}
open QPBXW3 QPBXM3W

mutual
theorem wf_revF : ∀ f : Flow, WordFlow f → WordFlow (revF f)
  | .port d q, _ => WordFlow.port d q
  | .node d _ kids rows, h => by
      cases h with
      | node _ _ _ hk => exact WordFlow.node d (revL kids) rows (wf_revL kids hk)
theorem wf_revL : ∀ fs : List Flow, AllW fs → AllW (revL fs)
  | [], _ => by intro f hf; simp [revL] at hf
  | f :: fs, h => by
      intro g hg
      rw [revL, List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact wf_revL fs (fun x hx => h x (List.mem_cons_of_mem _ hx)) g hg
      · exact wf_revF f (h f List.mem_cons_self)
end

theorem allW_mk (o : Bool) : AllW (if o then [mkO] else []) := by
  intro f hf
  cases o
  · simp at hf
  · simp only [ite_true, List.mem_singleton] at hf
    subst hf
    exact WordFlow.port _ _

theorem allW_slot_node (c c' : ℤ) (ch2 : Finset ℤ) (o : Bool) (kids : List Flow)
    (rows : List (ℕ × ℤ × ℕ)) (hk : AllW kids) :
    WordFlow (.node (c' - c) .word ((if o then [mkO] else []) ++ kids ++ [portOf c' ch2]) rows) := by
  refine WordFlow.node _ _ _ ?_
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · rcases List.mem_append.1 hg with hg | hg
    · exact allW_mk o g hg
    · exact hk g hg
  · simp only [List.mem_singleton] at hg
    subst hg
    exact portOf_w _ _

theorem slotO_w (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (h : ∀ c r, AllW (inner c r).1 ∧ AllW (inner c r).2.1) :
    AllW (slotO c r W T T' inner rows).1 ∧ AllW (slotO c r W T T' inner rows).2.1 := by
  unfold slotO
  simp only
  refine ⟨?_, ?_⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact portOf_w _ _
    · exact allW_slot_node _ _ _ _ _ _ (h _ _).1
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact portOf_w _ _
    · exact allW_slot_node _ _ _ _ _ _ (h _ _).2

theorem spineO_w {m : ℕ} (g : Fin m → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (a : Fin m → ℤ) (hg : ∀ k c r, AllW (g k c r).1 ∧ AllW (g k c r).2.1) :
    ∀ (ks : List (Fin m)) (p : ℤ) (r : ℤ → Bool),
      AllW (spineO g a ks p r).1 ∧ AllW (spineO g a ks p r).2.1
  | [], _, _ => ⟨by intro f hf; simp [spineO] at hf, by intro f hf; simp [spineO] at hf⟩
  | k :: ks, p, r => by
      have ih := spineO_w g a hg ks (a k) (g k (a k) r).2.2
      have hk := hg k (a k) r
      simp only [spineO]
      refine ⟨?_, ?_⟩
      · intro f hf
        simp only [List.mem_singleton] at hf
        subst hf
        refine WordFlow.node _ _ _ ?_
        intro g' hg'
        rcases List.mem_append.1 hg' with h | h
        · exact hk.1 g' h
        · exact ih.1 g' h
      · intro f hf
        simp only [List.mem_singleton] at hf
        subst hf
        refine WordFlow.node _ _ _ ?_
        intro g' hg'
        rcases List.mem_append.1 hg' with h | h
        · exact hk.2 g' h
        · exact ih.2 g' h

theorem flO_w (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) :
    ∀ (τ : LEx L) (c : ℤ) (r : ℤ → Bool),
      AllW (flO plusAt val keep τ c r).1 ∧ AllW (flO plusAt val keep τ c r).2.1
  | .opq _, _, _ => ⟨by intro f hf; simp [flO] at hf, by intro f hf; simp [flO] at hf⟩
  | .un k S z z' a, c, r => by
      rw [flO]
      exact slotO_w _ _ _ _ _ _ _ fun c' r' => flO_w plusAt val keep a c' r'
  | .word cc S0 z0 z0' a0 m S z z' as, c, r => by
      rw [flO]
      simp only
      have h0 := slotO_w c r (img S0) (tgt S0 z0 (plusAt 0)) (tgt S0 z0' (plusAt 0))
        (fun c' r' => flO plusAt val keep a0 c' r') (fun _ => [])
        (fun c' r' => flO_w plusAt val keep a0 c' r')
      have hsp := spineO_w
        (fun k c' r' => slotO c' r' (img (S k)) (tgt (S k) (z k) (plusAt 0))
          (tgt (S k) (z' k) (plusAt 0)) (fun c'' r'' => flO plusAt val keep (as k) c'' r'')
          (fun _ => []))
        (fun k => if h : (img (S k)).Nonempty then (img (S k)).min' h else (QPBXW3.anch (as k)).getD c)
        (fun k c' r' => slotO_w _ _ _ _ _ _ _ fun c'' r'' => flO_w plusAt val keep (as k) c'' r'')
      refine ⟨?_, ?_⟩
      · intro f hf
        rcases List.mem_append.1 hf with hf | hf
        · exact h0.1 f hf
        · exact (hsp _ _ _).1 f hf
      · intro f hf
        rcases List.mem_append.1 hf with hf | hf
        · exact h0.2 f hf
        · exact (hsp _ _ _).2 f hf

/-- **WORD-O (proved)**: the two-pass codes are word-only. -/
theorem wordFlow_toTermO (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) :
    WordFlow (toTermO plusAt val keep q piv τ).flow := by
  unfold toTermO
  refine WordFlow.node _ _ _ ?_
  have h := flO_w plusAt val keep τ q fun _ => false
  intro f hf
  rcases List.mem_append.1 hf with hf | hf
  · exact h.1 f hf
  · exact wf_revL _ h.2 f hf

end Word

end QPBXLab
