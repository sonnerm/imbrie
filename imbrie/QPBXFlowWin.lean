import imbrie.QPBXWO3
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms

/-! # QPBXFlowWin · the window bits of `toTermC` without a consistency lemma (design round FLOW-D)

Round QA (2026-12-08), design round **FLOW-D** of the BX ladder; work order `BX_workorder4_flow.md`.

**Verdict on the consistency lemma** (`BX_workorder3.md` §3 row FLOW, §6): as needed for `toTermC`
it is **false** (`QPBXFlowCex`): `antisym` keeps both blocks of every shell inside one labeled term,
so a nested shell whose labels follow the adjoint block enters with the wrong running label and its
own principal's charge is paid at its entry port and again at its parent's exit port. On a chain of
`d` nested shells over one flipping leaf the window bits are `2d − 1`, against `1` for the
consistently oriented labeling of the same monomial. Sorting colleagues by anchor (not product
order) and the single adjusting port per slot (window = span, not cardinality) add two more ways
in which charges are re-paid. A consistency-based `flow_win` would need side bits and the product
order of overlapping colleagues (CP2-T §§4.1, 7.1), i.e. a different encoder.

**It is not needed.** This file proves, for **every** labeled term, consistent or not:

  `Σ wlen (toTermC τ) ≤ 2 · labHull τ`,  `labHull τ = Σ_{labeled slots} (hull length of the slot's sites)`

(`win_toTermC_le`): each labeled slot emits two adjusting ports whose charges lie in the slot's
sites, so each window is at most the hull of those sites; unlabeled slots emit empty ports. FLOW's
window field therefore reduces to the **label mass** `labHull τ ≤ K_w n` of Y's expansion
(`QPBXFlowWO.LabRunStmt`), a property of Y's cut: with crowded outputs cut (Y-D's `cutY`), the
labeled slots of a term are the root's principal slot and the principal slots of the colleague
shells of the root's seed chain, whose principals are opaque, and `Σ` of their windows is linear in
`n` (antichain of colleague principals, CP2-B §4; window lengths, QUPortLen). Without that cut
(labeled shells nested over `~ log n` stages) the bound is not linear: QU_PORT finding 2, and the
counterexample shows `toTermC` cannot do better than `labHull` on such terms.

Everything here is about `QPBXT.LEx` and `QPBXW3.flC` only: it survives any change of `TEx` or
`texShellAt` that keeps `LEx` and `flC`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL QPT2Cat QPT2Code QPBXT

namespace QPBXFlow

/-! ## Window bits of flows -/

/-- The window bits of one flow. -/
def winF (f : Flow) : ℕ := ((QPT2Code.compile f).map wlen).sum

/-- The window bits of a list of flows. -/
def winL (fs : List Flow) : ℕ := ((QPT2Code.compileL fs).map wlen).sum

theorem winL_nil : winL [] = 0 := by simp [winL, QPT2Code.compileL]

theorem winL_cons (f : Flow) (fs : List Flow) : winL (f :: fs) = winF f + winL fs := by
  simp [winL, winF, QPT2Code.compileL]

theorem winL_append : ∀ fs fs' : List Flow, winL (fs ++ fs') = winL fs + winL fs'
  | [], fs' => by simp [winL_nil]
  | f :: fs, fs' => by
    rw [List.cons_append, winL_cons, winL_cons, winL_append fs fs']
    ring

theorem winF_port (d : ℤ) (q : List Bool) : winF (.port d q) = q.length := by
  simp [winF, QPT2Code.compile, wlen]

theorem winF_node_word (d : ℤ) (kids : List Flow) (rows : List (ℕ × ℤ × ℕ)) :
    winF (.node d .word kids rows) = winL kids := by
  have hr : ((rowOps rows).map wlen).sum = 0 := by
    induction rows with
    | nil => simp [rowOps]
    | cons r rs ih => simpa [rowOps, wlen] using ih
  simp [winF, winL, QPT2Code.compile, Kind.pre, Kind.post, wlen, hr]

/-! ## Hulls -/

/-- **The hull length of a set of sites** (`0` if empty). -/
def hullLen (W : Finset ℤ) : ℕ :=
  if h : W.Nonempty then (W.max' h - W.min' h).toNat + 1 else 0

/-- **An adjusting port's window is at most the hull of the slot's sites.** -/
theorem winF_portOf_le (c : ℤ) {ch W : Finset ℤ} (hs : ch ⊆ W) :
    winF (QPBXT.portOf c ch) ≤ hullLen W := by
  unfold QPBXT.portOf
  split_ifs with h
  · rw [winF_port, List.length_ofFn]
    have hW : W.Nonempty := h.mono hs
    have h1 : W.min' hW ≤ ch.min' h := Finset.min'_subset h hs
    have h2 : ch.max' h ≤ W.max' hW := Finset.max'_subset h hs
    unfold hullLen
    simp only [hW, dite_true]
    omega
  · rw [winF_port]; simp

theorem chargeOf_sub (r : ℤ → Bool) (W T : Finset ℤ) : QPBXT.chargeOf r W T ⊆ W :=
  Finset.filter_subset _ _

/-- **One slot**: two adjusting ports, each at most the hull, plus the child's flow. -/
theorem winL_slotFlow_le (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) (B : ℕ)
    (hB : ∀ c r, winL (inner c r).1 ≤ B) :
    winL (QPBXT.slotFlow c r W T T' inner rows).1 ≤ 2 * hullLen W + B := by
  unfold QPBXT.slotFlow
  simp only
  rw [winL_cons, winL_cons, winL_nil, winF_node_word, winL_append, winL_cons, winL_nil]
  have h1 := winF_portOf_le c (chargeOf_sub r W T)
  have h2 := winF_portOf_le (if h : W.Nonempty then W.min' h else c)
    (chargeOf_sub (inner (if h : W.Nonempty then W.min' h else c)
      (QPBXT.flipSet r (QPBXT.chargeOf r W T))).2 W T')
  have h3 := hB (if h : W.Nonempty then W.min' h else c) (QPBXT.flipSet r (QPBXT.chargeOf r W T))
  omega

/-- **The spine**: the window bits of the chained slots are the sum of theirs. -/
theorem winL_spine_le {m : ℕ} (g : Fin m → ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool))
    (B : Fin m → ℕ) (hB : ∀ k c r, winL (g k c r).1 ≤ B k) (a : Fin m → ℤ) :
    ∀ (ord : List (Fin m)) (p : ℤ) (r : ℤ → Bool),
      winL (QPBXW3.spine g a ord p r).1 ≤ (ord.map B).sum
  | [], _, _ => by simp [QPBXW3.spine, winL_nil]
  | k :: ks, p, r => by
    simp only [QPBXW3.spine, List.map_cons, List.sum_cons]
    rw [winL_cons, winL_nil, winF_node_word, winL_append]
    have h1 := hB k (a k) r
    have h2 := winL_spine_le g B hB a ks (a k) (g k (a k) r).2
    omega

/-! ## The label mass and the bound -/

section Lab
variable {L : ℕ}

/-- **The label mass of a labeled term**: the hull lengths of the sites of all its slots
(`0` for an unlabeled slot). -/
def labHull : LEx L → ℕ
  | .opq _ => 0
  | .un _ S _ _ a => hullLen (QPBXT.img S) + labHull a
  | .word _ S0 _ _ a0 m S _ _ as =>
      hullLen (QPBXT.img S0) + labHull a0 + ∑ k : Fin m, (hullLen (QPBXT.img (S k)) + labHull (as k))

/-- **The window bits of the canonical flow are at most twice the label mass**, from every cursor
and running label, for every labeled term. -/
theorem winL_flC_le (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) :
    ∀ (τ : LEx L) (c : ℤ) (r : ℤ → Bool),
      winL (QPBXW3.flC plusAt val keep τ c r).1 ≤ 2 * labHull τ
  | .opq _, c, r => by simp [QPBXW3.flC, winL_nil]
  | .un k S z z' a, c, r => by
    rw [QPBXW3.flC, labHull]
    have := winL_slotFlow_le c r (QPBXT.img S) (QPBXT.tgt S z (QPBXT.slotPlus plusAt k))
      (QPBXT.tgt S z' (QPBXT.slotPlus plusAt k))
      (fun c' r' => QPBXW3.flC plusAt val keep a c' r') (QPBXT.nodeRows plusAt val keep k z z')
      (2 * labHull a)
      (fun c' r' => winL_flC_le plusAt val keep a c' r')
    omega
  | .word cc S0 z0 z0' a0 m S z z' as, c, r => by
    rw [QPBXW3.flC, labHull]
    simp only
    rw [winL_append]
    have h0 := winL_slotFlow_le c r (QPBXT.img S0) (QPBXT.tgt S0 z0 (plusAt 0))
      (QPBXT.tgt S0 z0' (plusAt 0)) (fun c' r' => QPBXW3.flC plusAt val keep a0 c' r') (fun _ => []) (2 * labHull a0)
      (fun c' r' => winL_flC_le plusAt val keep a0 c' r')
    have hsp := winL_spine_le
      (fun k c' r' => QPBXT.slotFlow c' r' (QPBXT.img (S k)) (QPBXT.tgt (S k) (z k) (plusAt 0))
        (QPBXT.tgt (S k) (z' k) (plusAt 0))
        (fun c'' r'' => QPBXW3.flC plusAt val keep (as k) c'' r'') (fun _ => []))
      (fun k => 2 * hullLen (QPBXT.img (S k)) + 2 * labHull (as k))
      (fun k c' r' => winL_slotFlow_le c' r' _ _ _ _ _ (2 * labHull (as k))
        (fun c'' r'' => winL_flC_le plusAt val keep (as k) c'' r''))
    have hperm : ∀ ord : List (Fin m), ord.Perm (List.finRange m) →
        (ord.map fun k => 2 * hullLen (QPBXT.img (S k)) + 2 * labHull (as k)).sum =
          2 * ∑ k : Fin m, (hullLen (QPBXT.img (S k)) + labHull (as k)) := by
      intro ord h
      rw [(h.map _).sum_eq, ← Fin.sum_univ_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    refine le_trans (add_le_add h0 (le_trans (hsp _ _ _ _) (le_of_eq (hperm _ ?_)))) ?_
    · exact List.mergeSort_perm _ _
    · omega

/-- **`flow_win` of `toTermC` is at most twice the label mass.** -/
theorem win_toTermC_le (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) :
    (((QPT2Code.compile (QPBXW3.toTermC plusAt val keep q piv τ).flow).map wlen).sum) ≤ 2 * labHull τ := by
  have h := winF_node_word 0 (QPBXW3.flC plusAt val keep τ q fun _ => false).1 []
  have h' : (((QPT2Code.compile (QPBXW3.toTermC plusAt val keep q piv τ).flow).map wlen).sum) =
      winL (QPBXW3.flC plusAt val keep τ q fun _ => false).1 := h
  rw [h']
  exact winL_flC_le plusAt val keep τ q _

end Lab

end QPBXFlow
