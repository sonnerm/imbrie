import imbrie.FiniteOrderLie

/-! # Sitewise control of discarded terms under subsequent rotations -/

noncomputable section
open MBL MBL.Imbrie BoundedMBL BoundedMBL.Interaction NormedSpace
open scoped Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.LogSquaredSweep

variable {L : ℕ} {ι κ χ : Type} [Fintype ι] [Fintype κ] [Fintype χ]

/-- Carry the original error terms and the positive-order Lie terms at their
respective supports. -/
def errorTransport (A : Interaction L ι) (X : Interaction L κ) :=
  X.append (lieTail A X transportCoeff)

theorem transport_error (A : Interaction L ι) (X : Interaction L κ)
    (sk : star A.total = -A.total) (ai : A.Intervals) (xi : X.Intervals)
    {η η' a h : ℝ} (η'0 : 0 ≤ η') (weights : η' < η)
    (a0 : 0 ≤ a) (h0 : 0 ≤ h) (ha : A.Bounded η a) (hx : X.Bounded η h)
    (half : 4 * Real.exp 1 * a / (η - η') ≤ 1/2) :
    let B := errorTransport A X
    B.total = inEigenbasis (ClearSweep.frame A sk) X.total ∧
      B.Intervals ∧ B.Bounded η' (2 * h) := by
  let q := 4 * Real.exp 1 * a / (η - η')
  change q ≤ 1/2 at half
  have small : q < 1 := half.trans_lt (by norm_num)
  obtain ⟨ints, bound, series, _⟩ := lieTail_cert_any A X transportCoeff
    (by simp [transportCoeff]) transportCoeff_bounds ai xi η'0 weights a0 h0 ha hx small
  have price : h * q / (1 - q) ≤ h := by
    apply (div_le_iff₀ (sub_pos.mpr small)).mpr
    exact mul_le_mul_of_nonneg_left (by linarith only [half]) h0
  refine ⟨?_, intervals_append xi ints, ?_⟩
  · simpa only [ClearSweep.frame, inEigenbasis, star_exp, sk, errorTransport, append_total]
      using (rotated_kept A X series).symm
  · intro i
    exact ((bounded_append (hx.weaken weights.le) bound i).trans
      (add_le_add_right price h)).trans_eq (by ring)

/-- The discarded long correction keeps its interval supports and gains the
exponential factor from the difference of the two spatial weights. -/
theorem long_error (W : ℕ) (A : Interaction L ι) (R : Interaction L χ)
    (S : Interaction L κ) (D : Op L) (cancel : A.total * D - D * A.total = -S.total)
    (ai : A.Intervals) (ri : R.Intervals) (si : S.Intervals)
    {μ ν a b m η' : ℝ} (ν0 : 0 ≤ ν) (weights : ν < μ) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (ha : A.Bounded μ a) (hr : R.Bounded μ b) (hs : S.Bounded μ b)
    (small : 4 * Real.exp 1 * a / (μ - ν) < 1)
    (price : (b + 2*b) * (4 * Real.exp 1 * a / (μ - ν)) /
      (1 - 4 * Real.exp 1 * a / (μ - ν)) ≤ m)
    (retain : η' ≤ ν) :
    let E := (SweptPulledLie.correction A R S).hermitianPart.long W
    E.Intervals ∧ E.Bounded η' (Real.exp (-(ν - η') * W) * m) := by
  obtain ⟨_, ints, bound⟩ :=
    SweptPulledLie.eliminate A R S D cancel ai ri si ν0 weights a0 b0 b0 ha hr hs small
  exact ⟨intervals_select ints.hermitianPart _,
    long_bounded retain (fun i => (bound.hermitianPart i).trans price) W⟩

end ImbrieModel.Multiscale.LogSquaredSweep
