import imbrie.InstalledResponse
import imbrie.FrozenEpochGrouping

/-! # Exponentially improved field response for long supports -/

noncomputable section
open MBL Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FiniteOrder.BankResponse
variable {L : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Lowering the spatial weight of a support tail pays the same exponential
factor for a clear-field secant as for its deterministic weighted mass. -/
theorem long_weight_responseMass (A : Interaction L ι) (B : Interaction L κ)
    (W : ℕ) {μ ν : ℝ} (weak : ν ≤ μ) :
    responseMass ν (A.long W) (B.long W) ≤ Real.exp (-(μ-ν)*W)*responseMass μ A B := by
  unfold responseMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  by_cases h : W ≤ S.card
  · simp only [FrozenEpoch.long_piece,h,ite_true]
    rw [← mul_assoc,← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have w := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h : (W:ℝ) ≤ S.card) (sub_nonneg.mpr weak)
    nlinarith only [w]
  · simp only [FrozenEpoch.long_piece,h,ite_false,sub_self,norm_zero,mul_zero]
    positivity

theorem long_weight_response {o : ℤ} {paid : Disorder → Hulls L}
    {X : Disorder → Interaction L ι} {μ ν e : ℝ}
    (h : BankResponse o paid X μ e) (W : ℕ) (weak : ν ≤ μ) :
    BankResponse o paid (fun ω => (X ω).long W) ν (Real.exp (-(μ-ν)*W)*e) := by
  refine ⟨(h.long W).measurable_bank,?_⟩
  intro ω i x y f hx hy
  exact (long_weight_responseMass (X (f x)) (X (f y)) W weak).trans
    ((mul_le_mul_of_nonneg_left (h.secant ω i x y hx hy) (Real.exp_pos _).le).trans_eq
      (by ring))

end ImbrieModel.Multiscale.FiniteOrder.BankResponse
