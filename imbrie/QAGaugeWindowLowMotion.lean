import imbrie.PXNormR
import imbrie.PZT2g
import imbrie.QAGaugeWindowLow

/-! # Motion of the crowded short correction

The change of the reference need only be measured where the
ordinary seed reads it. Only the original reference is assumed
diagonal. A separate term measures the off-diagonal part of the
second reference, which vanishes for two diagonal runs.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX

namespace QAGauge

variable {L : ℕ} {D D' X X' : Op L} {δ δ' : ℝ}

theorem off_diff (A B : Op L) :
    ‖(A - pinch A) - (B - pinch B)‖ ≤ 2 * ‖A - B‖ := by
  have he : pinch A - pinch B = pinch (A - B) := by
    ext s t
    by_cases h : s = t
    · subst t
      simp [pinch]
    · simp [pinch,h]
  rw [sub_sub_sub_comm,he,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (NormR.norm_pinch_le _))

theorem gap_motion (D D' : Op L) (δ δ' : ℝ) (s : Config L) :
    |(D' s s).re / δ' - (D s s).re / δ - 0| ≤
      ‖D' - D‖ * |δ'⁻¹| + ‖D‖ * |δ'⁻¹ - δ⁻¹| := by
  have he : (D' s s).re / δ' - (D s s).re / δ =
      ((D'-D) s s).re * δ'⁻¹ + (D s s).re * (δ'⁻¹ - δ⁻¹) := by
    rw [Matrix.sub_apply,Complex.sub_re,div_eq_mul_inv,div_eq_mul_inv]
    ring
  rw [sub_zero,he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans
      (PZ.entry_norm_le _ s s)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans
      (PZ.entry_norm_le _ s s)) (abs_nonneg _))

theorem localLow_decompose (χ : Birth.Stage.Cutoff) (hδ : δ ≠ 0)
    (hD : D.IsHermitian) (X : Op L) :
    PX.comm (localInverse χ δ D X) D = localLow χ δ D X - X +
      PX.comm (localInverse χ δ D X) (D - pinch D) := by
  rw [← localLow_eq χ hδ hD X]
  unfold PX.comm
  rw [mul_sub,sub_mul]
  abel

def gapFee (D d δ δ' : ℝ) := d * |δ'⁻¹| + D * |δ'⁻¹ - δ⁻¹|

theorem localLow_motion (χ : Birth.Stage.Cutoff) (hδ : δ ≠ 0) (hδ' : δ' ≠ 0)
    (hD : D.IsHermitian) (hD' : D'.IsHermitian) (hd : D.IsDiag) :
    ‖PX.comm (localInverse χ δ' D' X') D' - PX.comm (localInverse χ δ D X) D‖ ≤
      (AHMultiplier.cost (AHMultiplier.residualBump χ) + 1) * ‖X' - X‖ +
        bumpPrice (AHMultiplier.residualBump χ) * gapFee ‖D‖ ‖D'-D‖ δ δ' * ‖X‖ +
        2 * ‖localInverse χ δ' D' X'‖ * ‖D' - pinch D'‖ := by
  have hdif := localLow_diff (X := X) (X' := X') χ (by positivity) (gap_motion D D' δ δ')
  rw [localLow_decompose χ hδ' hD' X',localLow_diag χ hδ hD hd X,add_sub_right_comm,
    sub_sub_sub_comm]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_)
    (NormR.norm_comm_le' _ _))
  rw [add_mul,one_mul]
  unfold gapFee
  exact (add_le_add_left hdif _).trans_eq (by ring)

end QAGauge
