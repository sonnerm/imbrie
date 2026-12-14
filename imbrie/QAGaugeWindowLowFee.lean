import imbrie.QAGaugeWindowLowMotion

/-! # Scalar costs of reconstruction

Retain the charge for a non-diagonal reference separately. This
charge disappears completely on a pair of diagonal zones.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX

namespace QAGauge

variable {L : ℕ} {D D' X X' : Op L} {δ δ' : ℝ}

def tilt (D : Op L) := ‖D - pinch D‖

theorem tilt_le (hd : D.IsDiag) : tilt D' ≤ 2 * ‖D'-D‖ := by
  have h : pinch D = D := hd.diagonal_diag
  simpa only [tilt,h,sub_self,sub_zero] using off_diff D' D

def lowFee (χ : Birth.Stage.Cutoff) (w w' a da r dr t : ℝ) :=
  (AHMultiplier.cost (AHMultiplier.residualBump χ) + 1) * (2*da) +
    bumpPrice (AHMultiplier.residualBump χ) * gapFee r dr w w' * (2*a) +
    2 * (PZ.c0 χ * w'⁻¹ * (2*(da+a))) * t

theorem localInverse_norm (χ : Birth.Stage.Cutoff) (hw : 0 < δ) (D X : Op L) :
    ‖localInverse χ δ D X‖ ≤ PZ.c0 χ * δ⁻¹ * ‖X‖ := by
  unfold localInverse
  rw [fW_of_ne χ hw.ne']
  exact PZ.schur0_bound χ hw (fun s => (D s s).re) X

theorem lowFee_motion (χ : Birth.Stage.Cutoff) (hw : 0 < δ) (hw' : 0 < δ')
    (hD : D.IsHermitian) (hD' : D'.IsHermitian) (hd : D.IsDiag)
    {a da r dr : ℝ} (ha : ‖X‖ ≤ a) (ha' : ‖X'-X‖ ≤ da) (hr : ‖D‖ ≤ r) (hr' : ‖D'-D‖ ≤ dr) :
    ‖PX.comm (localInverse χ δ' D' (X' - pinch X')) D' -
      PX.comm (localInverse χ δ D (X - pinch X)) D‖ ≤ lowFee χ δ δ' a da r dr (tilt D') := by
  refine (localLow_motion χ hw.ne' hw'.ne' hD hD' hd).trans ?_
  have h0 : 0 ≤ AHMultiplier.cost (AHMultiplier.residualBump χ) :=
    MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  have h1 := bumpPrice_nonneg (AHMultiplier.residualBump χ)
  have h2 := PZ.c0_nonneg χ
  have hx : ∀ Y : Op L, ‖Y - pinch Y‖ ≤ 2 * ‖Y‖ := fun Y =>
    (norm_sub_le _ _).trans ((add_le_add le_rfl (NormR.norm_pinch_le _)).trans_eq (two_mul _).symm)
  have hxa := (hx X).trans (mul_le_mul_of_nonneg_left ha zero_le_two)
  have hxb := (hx X').trans (mul_le_mul_of_nonneg_left
    ((norm_le_norm_sub_add _ _).trans (add_le_add ha' ha)) zero_le_two)
  have hga : 0 ≤ gapFee ‖D‖ ‖D'-D‖ δ δ' := by unfold gapFee; positivity
  have hgm : gapFee ‖D‖ ‖D'-D‖ δ δ' ≤ gapFee r dr δ δ' :=
    add_le_add (mul_le_mul_of_nonneg_right hr' (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hr (abs_nonneg _))
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ((off_diff X' X).trans
    (mul_le_mul_of_nonneg_left ha' zero_le_two)) (by positivity)) ?_) ?_
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hgm h1) hxa
      (norm_nonneg _) (mul_nonneg h1 (hga.trans hgm))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((localInverse_norm χ hw' _ _).trans (mul_le_mul_of_nonneg_left hxb (by positivity)))
      zero_le_two) (norm_nonneg _)

end QAGauge
