import imbrie.ext.anderson.LargeDisorder

/-!
# Uniform disorder

A concrete instance of `anderson_localized_of_small_density`: for the potential
uniformly distributed on `[-W, W]` with `W > 8`, the unit-hopping Anderson spin
chain is LIOM localized and almost every sample is sample localized. This also
shows that the hypotheses of the general theorem can be met.
-/

open MeasureTheory MBL
open scoped ENNReal NNReal

noncomputable section
namespace Anderson

/-- The density of the uniform distribution on `[-W, W]`. -/
def boxDensity (W : ℝ) : ℝ → ℝ≥0 :=
  fun v => if |v| ≤ W then Real.toNNReal (1 / (2 * W)) else 0

/-- The uniform distribution on `[-W, W]`. -/
def boxLaw (W : ℝ) : Measure ℝ := volume.withDensity fun v => (boxDensity W v : ℝ≥0∞)

theorem measurable_boxDensity (W : ℝ) : Measurable (boxDensity W) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_const measurable_const

theorem lintegral_boxDensity {W : ℝ} (hW : 0 < W) : ∫⁻ v, (boxDensity W v : ℝ≥0∞) = 1 := by
  have he : (fun v => (boxDensity W v : ℝ≥0∞)) =
      (Set.Icc (-W) W).indicator (fun _ => ENNReal.ofReal (1 / (2 * W))) := by
    funext v
    unfold boxDensity
    by_cases h : |v| ≤ W
    · have hm : v ∈ Set.Icc (-W) W := abs_le.mp h
      simp [h, hm, ENNReal.ofReal]
    · have hm : v ∉ Set.Icc (-W) W := fun hm => h (abs_le.mpr hm)
      simp [h, hm]
  rw [he, lintegral_indicator measurableSet_Icc, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by positivity)]
  have h1 : 1 / (2 * W) * (W - -W) = 1 := by
    field_simp
    ring
  rw [h1, ENNReal.ofReal_one]

theorem isProbabilityMeasure_boxLaw {W : ℝ} (hW : 0 < W) : IsProbabilityMeasure (boxLaw W) :=
  ⟨by
    rw [boxLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_boxDensity hW⟩

theorem smallDensity_boxLaw {W : ℝ} (hW : 0 < W) :
    SmallDensity (boxLaw W) (boxDensity W) (1 / (2 * W)) W where
  meas := measurable_boxDensity W
  law := rfl
  bound v := by
    unfold boxDensity
    have h0 : (0 : ℝ) ≤ 1 / (2 * W) := by positivity
    split_ifs
    · rw [Real.coe_toNNReal _ h0]
    · simpa using h0
  support v hv := by
    unfold boxDensity
    have h : ¬ |v| ≤ W := not_le.mpr hv
    simp [h]

/-- **Uniform disorder of width `W > 8`: the ensemble is LIOM localized.** -/
theorem anderson_localized_uniform (W : ℝ) (hW : 8 < W) [IsProbabilityMeasure (boxLaw W)] :
    IsLIOMLocalized (disorderLaw (boxLaw W)) spinFamily := by
  have hW0 : 0 < W := by linarith
  refine anderson_localized_of_small_density (boxLaw W) (boxDensity W) (1 / (2 * W)) W
    (smallDensity_boxLaw hW0) ?_
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

/-- **Uniform disorder of width `W > 8`: almost every sample is sample localized.** -/
theorem anderson_sample_uniform (W : ℝ) (hW : 8 < W) [IsProbabilityMeasure (boxLaw W)] :
    ∀ᵐ ω ∂(disorderLaw (boxLaw W)), IsLIOMLocalizedSample fun L => spinFamily L ω :=
  isLIOMLocalizedSample_ae (anderson_localized_uniform W hW)

end Anderson

end