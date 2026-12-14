import imbrie.FullVolume

/-! # Full Stage B for uniform disorder -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace ImbrieModel

/-- Uniform marginals on `[-1, 1]` at every site and in all three channels. -/
def uniformLaw : DisorderLaw where
  marginal _ := (1 / 2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Icc (-1) 1)
  probability _ := ⟨by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩
  supported _ := Measure.ae_smul_measure
    ((ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))).mono
      fun _ hx => abs_le.mpr hx) (1 / 2 : ℝ≥0∞)
  densityBound := 1 / 2
  dominated _ := by
    push_cast
    intro s
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_le_self s) _

theorem fullStageBStatement_uniformLaw : FullStageBStatement uniformLaw :=
  fullStageBStatement uniformLaw

end ImbrieModel
