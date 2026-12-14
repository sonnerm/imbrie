import imbrie.QAGaugeWindow
import imbrie.QAGaugePositiveRead

/-! # Reading a row from interior bounds

The total positive contribution is independent of the correspondence.
Consequently the grade-by-grade correspondence of the sample engine
bounds the positive readout for every correspondence of the two states.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QAGauge

variable {ρ : QPFRow.FormalRow} {w w' : I1WRun.WSt ρ.L} {Wc ε us : ℝ} {φ : ρ.κ → Fin ρ.L → ℝ}
    {S : Finset ρ.κ} {β : ρ.κ → ℝ} {x y : ρ.κ → ℝ}

theorem positive_on {K : Finset (Fin ρ.L)} (E : I1RLDefs.LocIso (QUNear.UL ρ.L) w.Y w'.Y)
    (h : MotionOn K Wc ε us S φ (fun k => |x k - y k|) E)
    (hu : ∀ j ∈ visiblePos ρ E, I1RLDefs.aSupp w.Y j ⊆ K)
    (hb : ∀ k ∈ S, ∑ j ∈ visiblePos ρ E, 2 * originalEnvelope Wc ε us (φ k)
      (w.Y.st.atom j) ≤ β k) (E' : I1RLDefs.LocIso (QUNear.UL ρ.L) w.Y w'.Y) :
    |∑ j ∈ posSet w.Y, QFEgNeed.dRow (ρ := ρ) w w' E' j| ≤ QPDRA2.rho S β x y := by
  rw [posSet_move,← posSet_move (ρ := ρ) E]
  have hv : ∑ j ∈ posSet w.Y, QFEgNeed.dRow (ρ := ρ) w w' E j =
      ∑ j ∈ visiblePos ρ E, QFEgNeed.dRow (ρ := ρ) w w' E j := by
    symm
    refine Finset.sum_subset (fun _ hj => mem_posSet.2 (Finset.mem_filter.1 hj).2.1) ?_
    intro j hj hv
    have hs : ¬ QFGeoExit.Sees ρ E j :=
      fun hs => hv (Finset.mem_filter.2 ⟨Finset.mem_univ _,mem_posSet.1 hj,hs⟩)
    exact sub_eq_zero.mpr (not_not.1 hs)
  rw [hv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ visiblePos ρ E, ∑ k ∈ S,
        2 * originalEnvelope Wc ε us (φ k) (w.Y.st.atom j) * |x k - y k| := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjK := hu j hj
      obtain ⟨_,hp,hs⟩ := Finset.mem_filter.1 hj
      have h1 := QFEgNeed.dRow_abs_le (ρ := ρ) w w' E j
      rw [ite_eq_left hs] at h1
      refine (h1.trans (mul_le_mul_of_nonneg_left (h j hp hjK) (by norm_num))).trans_eq ?_
      rw [Track.incoming,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm
    _ ≤ QPDRA2.rho S β x y := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hb k hk) (abs_nonneg _)

end QAGauge
