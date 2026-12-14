import imbrie.QFEtStart

/-! # The visits of all three prefix families are bounded by their own degree -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel ImbrieModel.Prefix.Inventory PX.SB PX.FC
open ImbrieModel.Birth.Stage (Numerics)

namespace QAJet
variable {L : ℕ}

variable {P : PX.Params} {n : Numerics} {μ : ℤ → Bool} {o : ℤ} {ω : Disorder}

theorem pos_short (i : I1ZDefs.PosIdxR (sOutYm P μ o L)) :
    Short (posTermYm P n μ ω o L i) :=
  ((sbs_run (L := L) P.χ n (K P) μ P.γ ω o (K P)).2.1 _ (List.get_mem _ _)).1

theorem ord_short (i : I1ZDefs.OrdIdxR (sOutYm P μ o L)) :
    Short (ordTermYm P n μ ω o L i) := by
  have h := sbs_run (L := L) P.χ n (K P) μ P.γ ω o (K P)
  unfold ordTermYm
  generalize (ordIsoYm P n μ ω o L).e.symm i.1 = k
  rcases k with k | k
  · exact (h.1 _ (List.get_mem _ k)).1
  · exact (h.2.2 k).1

theorem pend_short (q : I1ZDefs.PendIdxR (sOrigsYm P μ o L)) :
    Short (pendTermYm P n μ ω o L q) := by
  let r := origIdxYm P n μ ω o L q.1
  have h := sbs_prun (L := L) P.χ n (K P) μ P.γ ω o (K P) _ (List.get_mem _ r)
  have hl := (h.2 (((origOLYm P n μ ω o L).get r).e.symm q.2.1)).2
  have hs := h.1.1
  unfold Short at hs ⊢
  unfold pendTermYm
  exact Nat.le_of_add_le_add_right (hl.trans (by rw [Nat.add_comm _ _]; exact Nat.add_le_add_left hs _))

theorem inside_anchor {a y : I1ZRoster.RT L} {z : ℤ} (h : I1ZDefs.KeepZ a) (ha : a.visit ≤ y.visit) (hs : y.visit.len ≤ y.deg)
    (hv : y.visit.Mem z) {φ : Fin L → ℝ} (hφ : ∀ i, φ i ≤ |(((i.val : ℤ) - z : ℤ) : ℝ)| + 1) :
    φ (I1ZDefs.rlo a h) ≤ y.deg := by
  refine (hφ _).trans ?_
  rw [I1ZDefs.rlo_val, ← Int.cast_abs]
  unfold Birth.Geometry.Ival.len at hs
  unfold Birth.Geometry.Ival.Mem Birth.Geometry.Ival.hi at hv
  have hlo := ha.1
  have hhi := ha.2
  unfold Birth.Geometry.Ival.hi at hhi
  have hh : |a.visit.lo - z| + 1 ≤ (y.deg : ℤ) := by
    rw [abs_eq_max_neg]
    omega
  exact_mod_cast hh

theorem floor_le (s : I1ZRoster.RState L) (i : I1YDefs.PosIdxY s) (φ : Fin L → ℝ) :
    QRS4C.sFloor φ (QFEtStart.suppY s (.inr i)) ≤ φ (I1ZDefs.rlo _ i.1.2) := by
  apply QFEcFrz.sFloor_le
  exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)

end QAJet
