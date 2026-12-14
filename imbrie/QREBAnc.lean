import imbrie.QPBXEncF
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPCodexCellRule
import imbrie.QPCodexShellAddress
import imbrie.QPGateCTop
import imbrie.QPRun
import imbrie.QPSpineSel
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPT2Cover
import imbrie.QREBTopo
import imbrie.QREncAsm
import imbrie.QRM5Split
import imbrie.QXFinal3

/-! # QREBAnc · W2: anchor moves (`anc`) on a contact order restricted to the owned cells

Round of 2026-12-09, item W2 of `QREB_workorder.md`. New file only. Decision and reasons: the
"W2" section of `QR_EB_log.md`; frozen items: `QREB_W2_workorder.md`.

**Route chosen: (iii) the contact relation of a word is computed from the reach that the
restricted guide can actually charge** (`reachC`): at a `conj T` node the reach contributes the
cell mask `mask T (cells pos) U R` (empty at every non-owner occurrence of a clock) instead of the
whole `U ∩ ndS T`. Everything else in the encoder is unchanged (`flF3C`).

* Route (ii) (count modulo the shadow) is not enough: the per-record program length enters
  `QPT2Code.short` through `CountHyp.flow_bits` (`QPGateC.countHyp_actualG`, used by the type-II
  cover of `QRSME`), where the shadow is not fixed. The anchor bits must be linear per term.
* Route (i) fails on the current encoder: in a word whose colleagues each carry a conjugation by a
  common pre-formation clock, `reachF` makes all factors pairwise in contact, `topoF` is the
  product order (index order for all-right sides), and an alternating growth order
  `+1, −1, +2, −2, …` costs `≈ 2 m log₂ m` anchor bits.
* Route (iii) keeps every port: the restricted guide's charges lie in `reachC`
  (`reachC` ⊇ charges ∪ reads), the label thread is XOR, so any two linear extensions of the
  `reachC` contact order produce the same multiset of factor flows (frozen `SpineReorderStmt`). The
  window, ops and every bit component except `anc` are equal to those of `toTermF3`; only `anc`
  changes (frozen `BitsCEqStmt`). The old visiting order is a linear extension of the new contact
  order (proved here: `topoF_before`, `edgeWC_imp`, `orders_agree`).

**Proved here.** `mask_sub`, `usubF_sub_reachC`, `reachC_sub_reachF`, `rchWC_sub_rchW`,
`edgeWC_imp`, `pbF_antisymm`, `topoAux_before`, `topoF_before`, `orders_agree`,
`hardResidualC_of_parts`, `allRowsC_of_hard` (from the frozen `BitsCEqStmt`). -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPT2Cat QPT2Cover QPT2Code QPBXT
open QPBXEncF QPCodex.CellRule QPCodex.ShellAddress

namespace QREBAnc

variable {L : ℕ}

/-! ## 1. The restricted reach and the restricted contact order -/

/-- **The restricted reach**: as `reachF`, but a `conj T` node contributes only its cell mask
(the sites the restricted guide may charge there). -/
def reachC (cells : Cells L) (U : Finset ℤ) : LEx L → List ℕ → Finset ℤ
  | .opq e, _ => U ∩ ndS (TEx.teval e)
  | .un k S _ _ a, pos =>
      img S ∪ reachC cells U a (pos ++ [0]) ∪ (match k with
        | .conj T => mask T (cells pos) U (img S ∪ reachF U a)
        | _ => ∅)
  | .word _ S0 _ _ a0 m S _ _ as, pos =>
      img S0 ∪ reachC cells U a0 (pos ++ [0]) ∪
        (Finset.univ : Finset (Fin m)).biUnion fun k =>
          img (S k) ∪ reachC cells U (as k) (pos ++ [k.val + 1])

/-- The restricted reaches of the factors of a word at `pos`. -/
def rchWC (cells : Cells L) (U : Finset ℤ) (pos : List ℕ) (S0 : Finset (Fin L)) (a0 : LEx L)
    {m : ℕ} (S : Fin m → Finset (Fin L)) (as : Fin m → LEx L) : Fin (m + 1) → Finset ℤ := fun j =>
  Fin.cases (img S0 ∪ reachC cells U a0 (pos ++ [0]))
    (fun k => img (S k) ∪ reachC cells U (as k) (pos ++ [k.val + 1])) j

/-! ## 2. The encoder with the restricted contact order -/

section Enc

/-- **Rule 3 with the restricted contact order**: `flF3` with `rchWC` in place of `rchW`. -/
def flF3C (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (U : Finset ℤ) (g : Gd) : LEx L → List ℕ → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)
  | .opq e, pos, c, r =>
      let ch := g.chI pos ∩ (U ∩ ndS (TEx.teval e))
      ([portOf c ch], [portOf c ch], flipSet r ch)
  | .un k S z z' a, pos, c, r =>
      unF3 k (cells pos) U (img S ∪ reachF U a) (g.chI pos) (g.chO pos) c r fun r0 =>
        slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k)) (tgt S z' (slotPlus plusAt k))
          (fun c' r' => flF3C cells plusAt val keep U g a (pos ++ [0]) c' r')
          (nodeRows plusAt val keep k z z')
  | .word _ S0 z0 z0' a0 m S z z' as, pos, c, r =>
      let fac : Fin (m + 1) → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool) := fun j =>
        Fin.cases
          (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
            (tgt S0 z0' (plusAt 0))
            (fun c'' r'' => flF3C cells plusAt val keep U g a0 (pos ++ [0]) c'' r'')
            fun _ => [])
          (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
            ((g.chI (pos ++ [k.val + 1]) \ dropped (cells (pos ++ [k.val + 1])) U (as k)) ∩
              (img (S k) ∪ usubF (as k))) c' r'
            (img (S k)) (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
            (fun c'' r'' => flF3C cells plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
          j
      let anc : Fin (m + 1) → ℤ := fun j =>
        Fin.cases
          (if h : (img S0).Nonempty then (img S0).min' h else (QPBXW3.anch a0).getD c)
          (fun k => if h : (img (S k)).Nonempty then (img (S k)).min' h
            else (QPBXW3.anch (as k)).getD c) j
      let rch : Fin (m + 1) → Finset ℤ := fun j =>
        Fin.cases (img S0 ∪ reachC cells U a0 (pos ++ [0]))
          (fun k => img (S k) ∪ reachC cells U (as k) (pos ++ [k.val + 1])) j
      let e : Fin (m + 1) → Fin (m + 1) → Bool := fun j j' =>
        decide (j ≠ j') && decide (rch j ∩ rch j').Nonempty &&
          pbF (fun i => g.side (pos ++ [i])) j.val j'.val
      let sp := QPBXLab.spineO fac anc (topoF e anc) c r
      (hdrF g pos m ++ sp.1, hdrF g pos m ++ sp.2.1, sp.2.2)

/-- The window of pass 1 along a guide. -/
def costF3C (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (q : ℤ) (τ : LEx L) (g : Gd) : ℕ :=
  QPBXFlow.winL (flF3C cells plusAt val keep (usubF τ) g τ [] q fun _ => false).1

theorem costF3C_ex (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (q : ℤ) (τ : LEx L) :
    ∃ k, ∃ g : Gd, costF3C cells plusAt val keep q τ g = k :=
  ⟨_, default, rfl⟩

/-- The canonical guide of the restricted-contact encoder. -/
def gOpt3C (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (q : ℤ) (τ : LEx L) : Gd :=
  Classical.choose (Nat.find_spec (costF3C_ex cells plusAt val keep q τ))

/-- **The restricted-contact code of a labeled monomial**: pass 1, then pass 2 reversed. -/
def toTermF3C (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) : Term :=
  ⟨.node 0 .word
      ((flF3C cells plusAt val keep (usubF τ) (gOpt3C cells plusAt val keep q τ) τ [] q
          fun _ => false).1 ++
        QPBXLab.revL (flF3C cells plusAt val keep (usubF τ) (gOpt3C cells plusAt val keep q τ) τ []
          q fun _ => false).2.1) [],
    piv⟩

end Enc

/-! ## 3. The anchor-move functional -/

/-- Displacement bits of one spine visiting `l` from the cursor `p` (one pass). -/
def spineDisp {k : ℕ} (a : Fin k → ℤ) : List (Fin k) → ℤ → ℕ
  | [], _ => 0
  | x :: xs, p => nbits (a x - p).natAbs + spineDisp a xs (a x)

/-- **The anchor moves of a term** (both passes), for a choice `rf` of factor reach (by position)
and side bits `sd`: `2 Σ nbits|a_{π(i)} − a_{π(i−1)}|` along `topoF` at every word. With
`rf := fun _ a => reachF U a` this is the `anc` field of `QRM5.partsPass` (frozen `PartsAncStmt`);
with `rf := fun p a => reachC cells U a p` it is the `anc` of the restricted-contact code. -/
def ancG (rf : List ℕ → LEx L → Finset ℤ) (sd : List ℕ → Bool) :
    LEx L → List ℕ → ℤ → ℕ
  | .opq _, _, _ => 0
  | .un _ S _ _ a, pos, c => ancG rf sd a (pos ++ [0]) (entry (img S) c)
  | .word _ S0 _ _ a0 m S _ _ as, pos, c =>
      2 * spineDisp (QPBXEncFInj.ancW c S0 a0 S as)
          (topoF (QPBXEncFInj.edgeW (fun i => sd (pos ++ [i]))
            (fun j => Fin.cases (img S0 ∪ rf (pos ++ [0]) a0)
              (fun k => img (S k) ∪ rf (pos ++ [k.val + 1]) (as k)) j))
            (QPBXEncFInj.ancW c S0 a0 S as)) c +
        ancG rf sd a0 (pos ++ [0]) (entry (img S0) (QPBXEncFInj.ancW c S0 a0 S as 0)) +
        ∑ k : Fin m, ancG rf sd (as k) (pos ++ [k.val + 1])
          (entry (img (S k)) (QPBXEncFInj.ancW c S0 a0 S as k.succ))

/-! ## 4. Inclusions -/

theorem mask_sub (T : Op L) (N : Finset (Fin L)) (U R : Finset ℤ) :
    mask T N U R ⊆ U ∩ ndS T :=
  Finset.inter_subset_left

/-- The tracked sites lie in the restricted reach (so colleague jumps and slot reads do). -/
theorem usubF_sub_reachC (cells : Cells L) (U : Finset ℤ) :
    ∀ (a : LEx L) (pos : List ℕ), usubF a ⊆ reachC cells U a pos
  | .opq _, _ => by simp [usubF]
  | .un k S _ _ a, pos => by
      have ih := usubF_sub_reachC cells U a (pos ++ [0])
      simp only [usubF, reachC]
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (ih h))
  | .word _ S0 _ _ a0 m S _ _ as, pos => by
      have ih0 := usubF_sub_reachC cells U a0 (pos ++ [0])
      have ihk : ∀ k : Fin m, usubF (as k) ⊆ reachC cells U (as k) (pos ++ [k.val + 1]) :=
        fun k => usubF_sub_reachC cells U (as k) (pos ++ [k.val + 1])
      simp only [usubF, reachC]
      intro x hx
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with (h | h) | ⟨k, h | h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (ih0 h))
      · exact Or.inr ⟨k, Or.inl h⟩
      · exact Or.inr ⟨k, Or.inr (ihk k h)⟩

/-- **The restricted reach is inside the old reach.** -/
theorem reachC_sub_reachF (cells : Cells L) (U : Finset ℤ) :
    ∀ (a : LEx L) (pos : List ℕ), reachC cells U a pos ⊆ reachF U a
  | .opq _, _ => by simp [reachC, reachF]
  | .un k S _ _ a, pos => by
      have ih := reachC_sub_reachF cells U a (pos ++ [0])
      simp only [reachC, reachF]
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (ih h))
      · refine Finset.mem_union_right _ ?_
        cases k with
        | conj T => exact mask_sub T _ U _ h
        | _ => simp at h
  | .word _ S0 _ _ a0 m S _ _ as, pos => by
      have ih0 := reachC_sub_reachF cells U a0 (pos ++ [0])
      have ihk : ∀ k : Fin m, reachC cells U (as k) (pos ++ [k.val + 1]) ⊆ reachF U (as k) :=
        fun k => reachC_sub_reachF cells U (as k) (pos ++ [k.val + 1])
      simp only [reachC, reachF]
      intro x hx
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with (h | h) | ⟨k, h | h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (ih0 h))
      · exact Or.inr ⟨k, Or.inl h⟩
      · exact Or.inr ⟨k, Or.inr (ihk k h)⟩

theorem rchWC_sub_rchW (cells : Cells L) (U : Finset ℤ) (pos : List ℕ) (S0 : Finset (Fin L))
    (a0 : LEx L) {m : ℕ} (S : Fin m → Finset (Fin L)) (as : Fin m → LEx L) (j : Fin (m + 1)) :
    rchWC cells U pos S0 a0 S as j ⊆ QPBXEncFInj.rchW U S0 a0 S as j := by
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [rchWC, QPBXEncFInj.rchW, Fin.cases_zero]
    exact Finset.union_subset_union le_rfl (reachC_sub_reachF cells U a0 _)
  · simp only [rchWC, QPBXEncFInj.rchW, Fin.cases_succ]
    exact Finset.union_subset_union le_rfl (reachC_sub_reachF cells U (as k) _)

/-- **Every restricted contact edge is an old contact edge.** -/
theorem edgeWC_imp {m : ℕ} (sd : ℕ → Bool) (R R' : Fin (m + 1) → Finset ℤ) (hR : ∀ j, R j ⊆ R' j)
    (x y : Fin (m + 1)) (h : QPBXEncFInj.edgeW sd R x y = true) :
    QPBXEncFInj.edgeW sd R' x y = true := by
  simp only [QPBXEncFInj.edgeW, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨hne, ⟨z, hz⟩⟩, hp⟩ := h
  rw [Finset.mem_inter] at hz
  exact ⟨⟨hne, ⟨z, Finset.mem_inter.2 ⟨hR x hz.1, hR y hz.2⟩⟩⟩, hp⟩

/-! ## 5. Linear extensions and agreement of the two orders -/

/-- **The product order is a tournament**: on distinct factors exactly one direction holds. -/
theorem pbF_antisymm (sd : ℕ → Bool) (j j' : ℕ) (hne : j ≠ j') :
    pbF sd j j' = !pbF sd j' j := by
  unfold pbF
  by_cases h0 : j = 0
  · subst h0
    have h0' : j' ≠ 0 := Ne.symm hne
    simp [h0']
  · by_cases h0' : j' = 0
    · subst h0'; simp [h0]
    · simp only [h0, h0', ↓reduceIte]
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · cases sd j <;> cases sd j' <;> simp [h, Nat.not_lt.2 h.le]
      · cases sd j <;> cases sd j' <;> simp [h, Nat.not_lt.2 h.le]

/-- **`topoAux` is a linear extension of an acyclic relation.** -/
theorem topoAux_before {k : ℕ} (e : Fin k → Fin k → Bool) (a : Fin k → ℤ) (rk : Fin k → ℕ)
    (hrk : ∀ x y, e x y = true → rk x < rk y) :
    ∀ (f : ℕ) (rest : List (Fin k)), rest.Nodup → rest.length ≤ f →
      ∀ x ∈ rest, ∀ y ∈ rest, e x y = true →
        (topoAux e a f rest).idxOf x < (topoAux e a f rest).idxOf y
  | 0, rest, _, hl, x, hx, _, _, _ => by
      have : rest = [] := List.length_eq_zero_iff.1 (by omega)
      subst this; simp at hx
  | f + 1, rest, hnd, hl, x, hx, y, hy, hxy => by
      have hr : rest ≠ [] := List.ne_nil_of_mem hx
      set av := rest.filter fun j => rest.all fun j' => !e j' j with hav
      have hmem : ∀ j, j ∈ av ↔ j ∈ rest ∧ ∀ j' ∈ rest, e j' j = false := by
        intro j; simp [hav]
      have havne : av ≠ [] := by
        obtain ⟨m, hm, hmn⟩ := QREB.exists_noPred e rk hrk rest hr
        intro h0
        have := (hmem m).2 ⟨hm, hmn⟩
        rw [h0] at this; simp at this
      have hif : (if av = [] then rest else av) = av := by simp [havne]
      obtain ⟨z, hz, hzm, -⟩ := QREB.pickMin_spec a av havne
      have hstep : topoAux e a (f + 1) rest = z :: topoAux e a f (rest.erase z) := by
        simp only [topoAux]
        rw [← hav, hif, hz]
      have hzr := (hmem z).1 hzm
      have hyz : y ≠ z := by
        intro h; subst h
        have := hzr.2 x hx
        rw [hxy] at this; exact absurd this (by simp)
      rw [hstep]
      have hy' : y ∈ rest.erase z := (List.mem_erase_of_ne hyz).2 hy
      by_cases hxz : x = z
      · subst hxz
        rw [List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hyz)]
        omega
      · have hx' : x ∈ rest.erase z := (List.mem_erase_of_ne hxz).2 hx
        have hlen : (rest.erase z).length ≤ f := by
          rw [List.length_erase_of_mem hzr.1]; omega
        have ih := topoAux_before e a rk hrk f (rest.erase z) (hnd.erase z) hlen x hx' y hy' hxy
        rw [List.idxOf_cons_ne _ (Ne.symm hxz), List.idxOf_cons_ne _ (Ne.symm hyz)]
        omega

/-- **`topoF` is a linear extension** of an acyclic relation. -/
theorem topoF_before {k : ℕ} (e : Fin k → Fin k → Bool) (a : Fin k → ℤ) (rk : Fin k → ℕ)
    (hrk : ∀ x y, e x y = true → rk x < rk y) (x y : Fin k) (hxy : e x y = true) :
    (topoF e a).idxOf x < (topoF e a).idxOf y :=
  topoAux_before e a rk hrk k _ (List.nodup_finRange k) (by simp) x (List.mem_finRange x) y
    (List.mem_finRange y) hxy

/-- **The old and the restricted visiting orders agree on every restricted contact**: for
distinct factors whose restricted reaches meet, both orders follow the product order. -/
theorem orders_agree {m : ℕ} (sd : ℕ → Bool) (R R' : Fin (m + 1) → Finset ℤ)
    (hR : ∀ j, R j ⊆ R' j) (a : Fin (m + 1) → ℤ) (x y : Fin (m + 1)) (hne : x ≠ y)
    (hc : (R x ∩ R y).Nonempty) :
    ((topoF (QPBXEncFInj.edgeW sd R) a).idxOf x < (topoF (QPBXEncFInj.edgeW sd R) a).idxOf y ↔
      (topoF (QPBXEncFInj.edgeW sd R') a).idxOf x < (topoF (QPBXEncFInj.edgeW sd R') a).idxOf y) := by
  obtain ⟨rk, hrk⟩ := QREB.edgeW_rank sd R
  obtain ⟨rk', hrk'⟩ := QREB.edgeW_rank sd R'
  have hxv : x.val ≠ y.val := fun h => hne (Fin.ext h)
  have edge : ∀ u v : Fin (m + 1), u ≠ v → (R u ∩ R v).Nonempty → pbF sd u.val v.val = true →
      QPBXEncFInj.edgeW sd R u v = true := by
    intro u v huv hc' hp
    simp only [QPBXEncFInj.edgeW, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨huv, hc'⟩, hp⟩
  cases hp : pbF sd x.val y.val
  · have hp' : pbF sd y.val x.val = true := by
      have := pbF_antisymm sd x.val y.val hxv
      rw [hp] at this
      cases h : pbF sd y.val x.val
      · rw [h] at this; exact absurd this (by decide)
      · rfl
    have hcyx : (R y ∩ R x).Nonempty := by rwa [Finset.inter_comm]
    have e1 := edge y x (Ne.symm hne) hcyx hp'
    have e2 := edgeWC_imp sd R R' hR y x e1
    have b1 := topoF_before _ a rk hrk y x e1
    have b2 := topoF_before _ a rk' hrk' y x e2
    constructor <;> intro h <;> omega
  · have e1 := edge x y hne hc hp
    have e2 := edgeWC_imp sd R R' hR x y e1
    have b1 := topoF_before _ a rk hrk x y e1
    have b2 := topoF_before _ a rk' hrk' x y e2
    exact ⟨fun _ => b2, fun _ => b1⟩

/-! ## 6. The old `anc` field is `ancG` along the old reach -/

section PartsAnc
open QRM5

theorem spineParts_anc {m : ℕ} (f : Fin m → ℤ → (ℤ → Bool) → QPCodex.ShellAddress.Pass)
    (pf : Fin m → ℤ → (ℤ → Bool) → Parts) (a : Fin m → ℤ) (A : Fin m → ℤ → ℕ)
    (h : ∀ k c r, (pf k c r).anc = A k c) :
    ∀ (l : List (Fin m)) (p : ℤ) (r : ℤ → Bool),
      (spineParts f pf a l p r).anc = 2 * spineDisp a l p + (l.map fun k => A k (a k)).sum
  | [], _, _ => by simp [spineParts, spineDisp]
  | k :: ks, p, r => by
      have ih := spineParts_anc f pf a A h ks (a k) (f k (a k) r).2.2
      simp only [spineParts, Parts.add_anc, h, ih, spineDisp, List.map_cons, List.sum_cons]
      ring

/-- **The `anc` field of the residual parts is `ancG` along `reachF`** (validates the functional). -/
theorem partsPass_anc (plusAt : ℕ → Config L) (v : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (U : Finset ℤ) (g : Gd) :
    ∀ (a : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      (partsPass plusAt v keep U g a pos c r).anc = ancG (fun _ b => reachF U b) g.side a pos c
  | .opq _, _, _, _ => by simp [partsPass, ancG]
  | .un k S z z' a, pos, c, r => by
      have ih : ∀ c' r', (partsPass plusAt v keep U g a (pos ++ [0]) c' r').anc =
          ancG (fun _ b => reachF U b) g.side a (pos ++ [0]) c' :=
        fun c' r' => partsPass_anc plusAt v keep U g a (pos ++ [0]) c' r'
      simp only [partsPass, ancG]
      by_cases hs : isShell k = true
      · simp only [hs, ↓reduceIte]; exact ih _ _
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]; cases k <;> simp [unParts, slotParts, ih]
  | .word _ S0 z0 z0' a0 m S z z' as, pos, c, r => by
      have ih0 : ∀ c' r', (partsPass plusAt v keep U g a0 (pos ++ [0]) c' r').anc =
          ancG (fun _ b => reachF U b) g.side a0 (pos ++ [0]) c' :=
        fun c' r' => partsPass_anc plusAt v keep U g a0 (pos ++ [0]) c' r'
      have ihk : ∀ (k : Fin m) c' r', (partsPass plusAt v keep U g (as k) (pos ++ [k.val + 1]) c' r').anc =
          ancG (fun _ b => reachF U b) g.side (as k) (pos ++ [k.val + 1]) c' :=
        fun k c' r' => partsPass_anc plusAt v keep U g (as k) (pos ++ [k.val + 1]) c' r'
      set A : Fin (m + 1) → ℤ → ℕ := fun j c' =>
        Fin.cases (ancG (fun _ b => reachF U b) g.side a0 (pos ++ [0]) (entry (img S0) c'))
          (fun k => ancG (fun _ b => reachF U b) g.side (as k) (pos ++ [k.val + 1])
            (entry (img (S k)) c')) j with hAdef
      have hA : ∀ j c' r', (Fin.cases (fun c' r' => slotParts (g.ori (pos ++ [0])) c' r' (img S0)
          (tgt S0 z0 (plusAt 0)) (tgt S0 z0' (plusAt 0))
          (fun c'' r'' => residualPass plusAt v keep U g a0 (pos ++ [0]) c'' r'')
          (fun c'' r'' => partsPass plusAt v keep U g a0 (pos ++ [0]) c'' r'') fun _ => [])
          (fun k c' r' => collParts (g.ori (pos ++ [k.val + 1]))
            (g.chI (pos ++ [k.val + 1]) ∩ (img (S k) ∪ usubF (as k))) c' r' (img (S k))
            (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
            (fun c'' r'' => residualPass plusAt v keep U g (as k) (pos ++ [k.val + 1]) c'' r'')
            (fun c'' r'' => partsPass plusAt v keep U g (as k) (pos ++ [k.val + 1]) c'' r'')) j
            c' r' : Parts).anc = A j c' := by
        intro j c' r'
        refine Fin.cases ?_ (fun k => ?_) j
        · simp [slotParts, ih0, hAdef]
        · simp [collParts, slotParts, ihk, hAdef]
      rw [partsPass, ancG]
      simp only [Parts.add_anc]
      rw [spineParts_anc _ _ _ A hA]
      have hfun : (fun k => A k (QPBXEncFInj.ancW c S0 a0 S as k)) =
          Fin.cases (A 0 (QPBXEncFInj.ancW c S0 a0 S as 0))
            (fun k : Fin m => A k.succ (QPBXEncFInj.ancW c S0 a0 S as k.succ)) := by
        funext k
        cases k using Fin.cases <;> simp only [Fin.cases_zero, Fin.cases_succ]
      rw [hfun, QRM5.visit_sum]
      simp [hAdef]
      unfold QPBXEncFInj.rchW
      ring

end PartsAnc

/-! ## 7. Frozen statements (Sonnet/Opus items of `QREB_W2_workorder.md`) -/

section Frozen

/-- **Locality of a factor family** with respect to reaches `R`: the flows read the running label
only on `R j`, and the label changes only on `R j`, by an XOR that depends only on the label on
`R j`. -/
def FacLocal {m : ℕ} (fac : Fin m → ℤ → (ℤ → Bool) → QPCodex.ShellAddress.Pass)
    (R : Fin m → Finset ℤ) : Prop :=
  (∀ j c r r', (∀ x ∈ R j, r x = r' x) →
    (fac j c r).1 = (fac j c r').1 ∧ (fac j c r).2.1 = (fac j c r').2.1 ∧
      ∀ x, xor ((fac j c r).2.2 x) (r x) = xor ((fac j c r').2.2 x) (r' x)) ∧
  (∀ j c r x, x ∉ R j → (fac j c r).2.2 x = r x)

/-- The factor flows of a spine in visiting order, with their indices. -/
def spineFac {m : ℕ} (fac : Fin m → ℤ → (ℤ → Bool) → QPCodex.ShellAddress.Pass) (a : Fin m → ℤ) :
    List (Fin m) → (ℤ → Bool) → List (Fin m × List Flow × List Flow)
  | [], _ => []
  | k :: ks, r =>
      (k, (fac k (a k) r).1, (fac k (a k) r).2.1) :: spineFac fac a ks (fac k (a k) r).2.2

/-- **W2-B (Sonnet): reordering a spine along a contact-respecting permutation.** Two factor
families with the same label effect, both local for `R`, visited along two orders that agree on
every pair of factors whose reaches meet, produce the same factor flows (indexed, up to
permutation) and the same final label. -/
def SpineReorderStmt : Prop :=
  ∀ (m : ℕ) (fac fac' : Fin m → ℤ → (ℤ → Bool) → QPCodex.ShellAddress.Pass)
    (R : Fin m → Finset ℤ) (a : Fin m → ℤ) (l l' : List (Fin m)) (r : ℤ → Bool),
    FacLocal fac R → FacLocal fac' R → (∀ j c r, (fac j c r).2.2 = (fac' j c r).2.2) →
    l.Nodup → l.Perm l' →
    (∀ x ∈ l, ∀ y ∈ l, x ≠ y → (R x ∩ R y).Nonempty →
      (l.idxOf x < l.idxOf y ↔ l'.idxOf x < l'.idxOf y)) →
    ∃ ρ : Fin m → (ℤ → Bool),
      spineFac fac a l r = l.map (fun k => (k, (fac k (a k) (ρ k)).1, (fac k (a k) (ρ k)).2.1)) ∧
      (spineFac fac' a l' r).Perm
        (l.map fun k => (k, (fac' k (a k) (ρ k)).1, (fac' k (a k) (ρ k)).2.1)) ∧
      ∀ p p' : ℤ, (QPBXLab.spineO fac a l p r).2.2 = (QPBXLab.spineO fac' a l' p' r).2.2

/-- **W2-A (Sonnet): locality of both rule-3 encoders for the restricted reach.** For every
subterm, both `flF3C` and `flF3` read the label only on `reachC`, change it only there, and have
the same label effect. -/
def FlLocalStmt : Prop :=
  ∀ (L : ℕ) (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) (a : LEx L) (pos : List ℕ),
    FacLocal (m := 1) (fun _ c r => flF3C cells plusAt val keep U g a pos c r)
        (fun _ => reachC cells U a pos) ∧
      FacLocal (m := 1) (fun _ c r => flF3 cells plusAt val keep U g a pos c r)
        (fun _ => reachC cells U a pos) ∧
      ∀ c r, (flF3C cells plusAt val keep U g a pos c r).2.2 =
        (flF3 cells plusAt val keep U g a pos c r).2.2

/-- **W2-C (Sonnet): the window is unchanged**, along every guide. -/
def CostEqStmt : Prop :=
  ∀ (L : ℕ) (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (q : ℤ) (τ : LEx L) (g : Gd),
    costF3C cells plusAt val keep q τ g = costF3 cells plusAt val keep q τ g

/-- **W2-C (Sonnet): the operations are unchanged and the field bits change by the anchor moves
only** (both at the canonical guide; `gOpt3C = gOpt3` by `gOpt3C_eq`). -/
def BitsCEqStmt : Prop :=
  ∀ (L : ℕ) (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L),
    (compile (toTermF3C cells plusAt val keep q piv τ).flow).length =
        (compile (toTermF3 cells plusAt val keep q piv τ).flow).length ∧
      ((compile (toTermF3C cells plusAt val keep q piv τ).flow).map fbits).sum +
          ancG (fun _ b => reachF (usubF τ) b) (gOpt3 cells plusAt val keep q τ).side τ [] q =
        ((compile (toTermF3 cells plusAt val keep q piv τ).flow).map fbits).sum +
          ancG (fun p b => reachC cells (usubF τ) b p) (gOpt3 cells plusAt val keep q τ).side τ [] q

/-- **The canonical guide does not change** once the windows agree. -/
theorem gOpt3C_eq (h : CostEqStmt) {L : ℕ} (cells : Cells L) (plusAt : ℕ → Config L)
    (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ) (τ : LEx L) :
    gOpt3C cells plusAt val keep q τ = gOpt3 cells plusAt val keep q τ := by
  have hf : costF3C cells plusAt val keep q τ = costF3 cells plusAt val keep q τ :=
    funext fun g => h L cells plusAt val keep q τ g
  have key : ∀ (f f' : Gd → ℕ), f = f' → ∀ (h1 : ∃ k, ∃ g, f g = k) (h2 : ∃ k, ∃ g, f' g = k),
      Classical.choose (Nat.find_spec h1) = Classical.choose (Nat.find_spec h2) := by
    intro f f' hff h1 h2
    subst hff
    rfl
  exact key _ _ hf _ _

end Frozen

end QREBAnc

/-! ## 8. The consumer on the restricted-contact code -/

namespace QREBAnc
open QPBXTC CLEx QPGateC QPBXTCLink QPSpine QPBXTCCertP QXFinal3 QREnc

section Term
variable {F : RuleFam} {γ : ℝ} (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L)
local notation "cellsY" => cellsR F γ L ω j i t (Y.cut L ω j i t)
local notation "cursor" => (CD.lo (key F γ ω L j i) + 1)

/-- The all-rows numeric cost of the restricted-contact code. -/
def allRowBitsC : ℕ :=
  ((compile (toTermF3C cellsY (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    cursor (fun _ => false) (toL τ)).flow).map fbits).sum

/-- **The anchor moves of the restricted-contact code** (both passes). -/
def ancRC : ℕ :=
  ancG (fun p b => reachC cellsY (usubF (toL τ)) b p)
    (gOpt3 cellsY (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) cursor (toL τ)).side
    (toL τ) [] cursor

/-- The hard residual of the restricted-contact code: new anchor moves, old jumps, leaves and
rotation ports (these three are order-invariant). -/
def hardBitsC : ℕ :=
  ancRC Y L ω j i t τ + (partsR Y L ω j i t τ).jmp + (partsR Y L ω j i t τ).leaf +
    (partsR Y L ω j i t τ).rot

/-- The old `anc` field is the old-order functional. -/
theorem partsR_anc :
    (partsR Y L ω j i t τ).anc =
      ancG (fun _ b => reachF (usubF (toL τ)) b)
        (gOpt3 cellsY (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) cursor (toL τ)).side
        (toL τ) [] cursor :=
  partsPass_anc _ _ _ _ _ _ _ _ _

/-- **The all-rows cost of the new code** is that of the old code with the anchor moves swapped. -/
theorem allRowBitsC_eq (hB : BitsCEqStmt) :
    allRowBitsC Y L ω j i t τ + (partsR Y L ω j i t τ).anc =
      allRowBitsR Y L ω j i t τ + ancRC Y L ω j i t τ := by
  rw [partsR_anc]
  exact (hB L _ _ _ _ _ _ _).2

end Term

section Star
variable (P : DisorderLaw)
local notation "F" => F3 P QUConst.qStar
local notation "Yref" γ => YRuleF3CO (P := P) (q := QUConst.qStar) γ

/-- **M5a on the restricted-contact code**: `4 · ancRC ≤ K n`. -/
def AncBoundC (γ : ℝ) (K : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpR (Yref γ)) L ω j i t,
      4 * ancRC (Yref γ) L ω j i t τ ≤ K * grade F γ ω L j i

/-- **M5 on the restricted-contact code** (same constant as `HardResidualBoundR`). -/
def HardResidualBoundC (γ : ℝ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpR (Yref γ)) L ω j i t,
      4 * hardBitsC (Yref γ) L ω j i t τ ≤ 122716 * grade F γ ω L j i

/-- The all-rows hypothesis of the restricted-contact code (same constant). -/
def AllRowsBitsBoundC (γ : ℝ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpR (Yref γ)) L ω j i t,
      allRowBitsC (Yref γ) L ω j i t τ ≤ 50000 * grade F γ ω L j i

/-- **M5 on the new code from its four parts**: only the anchor part is new. -/
theorem hardResidualC_of_parts {γ : ℝ} {Ka Kj Kl Kr : ℕ} (ha : AncBoundC P γ Ka)
    (hj : QREB.JmpBoundR P γ Kj) (hl : QREB.LeafBoundR P γ Kl) (hr : QREB.RotBoundR P γ Kr)
    (hK : Ka + Kj + Kl + Kr ≤ 122716) : HardResidualBoundC P γ := by
  intro L ω j i t hf τ hτ
  have h1 := ha L ω j i t hf τ hτ
  have h2 := hj L ω j i t hf τ hτ
  have h3 := hl L ω j i t hf τ hτ
  have h4 := hr L ω j i t hf τ hτ
  have h5 := Nat.mul_le_mul_right (grade F γ ω L j i) hK
  simp only [hardBitsC]
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at h5
  omega

/-- **The hard residual pays the all-rows cost of the new code** (as `allRowsR_of_hard`). -/
theorem allRowsC_of_hard (hB : BitsCEqStmt) {γ : ℝ} (hγ : (F).InRange γ)
    (hh : HardResidualBoundC P γ) : AllRowsBitsBoundC P γ := by
  intro L ω j i t hf τ hτ
  have he := easyBitsR_le_grade (P := P) (q := QUConst.qStar) (i := i) (t := t) hγ hf hτ
  obtain ⟨fl, hs, hfl⟩ := allRowBitsR_split (P := P) (q := QUConst.qStar) (i := i) (t := t) hγ hf hτ
  have h := hh L ω j i t hf τ hτ
  have hq := allRowBitsC_eq (Yref γ) L ω j i t τ hB
  simp only [hardBitsC] at h
  simp only [hardBitsR] at hs
  omega

/-- **W2-D (Sonnet, after W1 merges): the QA re-assembly on the restricted-contact code.** The
hypotheses are those of `QREnc.qaStatement_spineR_of_allRows` with `AllRowsBitsBoundR` replaced by
`AllRowsBitsBoundC`; the window hypothesis is literally unchanged (`CostEqStmt`, `gOpt3C_eq`). -/
def QAReassemblyCStmt : Prop :=
  ∀ ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop,
    (∀ γ, (F).InRange γ → AllRowsBitsBoundC P γ) →
    (∀ γ, (F).InRange γ → LabelBoundR P QUConst.qStar γ 35000) →
    (∀ γ, (F).InRange γ → ClsInputsW P γ (geoI F γ (ι γ))) →
    (∀ γ, (F).InRange γ → YInertR F γ (cutYO F γ (2 / 3)) (geoI F γ (ι γ))) →
    (∀ γ (hγ : (F).InRange γ), GeoOpenR P (geoI F γ (ι γ)) hγ (ledSp P γ)) →
    DanFieldsQ P → ImbrieModel.QAStatement P

/-- **QA on the restricted-contact code**, from the frozen items and the four M5 parts (only
`AncBoundC` differs from the old split). -/
theorem qaStatement_spineC (hQ : QAReassemblyCStmt P) (hB : BitsCEqStmt)
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (hb : ∀ γ, (F).InRange γ → HardResidualBoundC P γ)
    (hw : ∀ γ, (F).InRange γ → LabelBoundR P QUConst.qStar γ 35000)
    (hCls : ∀ γ, (F).InRange γ → ClsInputsW P γ (geoI F γ (ι γ)))
    (hI : ∀ γ, (F).InRange γ → YInertR F γ (cutYO F γ (2 / 3)) (geoI F γ (ι γ)))
    (hGeo : ∀ γ (hγ : (F).InRange γ), GeoOpenR P (geoI F γ (ι γ)) hγ (ledSp P γ))
    (hD : DanFieldsQ P) : ImbrieModel.QAStatement P :=
  hQ ι (fun γ hγ => allRowsC_of_hard P hB hγ (hb γ hγ)) hw hCls hI hGeo hD

end Star

end QREBAnc
