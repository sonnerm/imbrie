import imbrie.ext.anderson.weak_box.FiniteRatioChain

/-! Pairing for arbitrary exterior distributions and a nonempty finite gap,
including a point mass at zero for either missing exterior segment. -/
open MeasureTheory Set Function
open scoped ENNReal
namespace AndersonTransfer

/-- Average of the observed-site density over an exterior end ratio. -/
noncomputable def exteriorDensity (E : ℝ) (ρ : ℝ → ℝ≥0∞) (μ : Measure ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ u, ρ (E-u-s) ∂μ

theorem exteriorDensity_measurable (E : ℝ) {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ)
    (μ : Measure ℝ) [SFinite μ] : Measurable (exteriorDensity E ρ μ) := by
  unfold exteriorDensity
  apply Measurable.lintegral_prod_right
  unfold Function.uncurry
  fun_prop

/-- First weighted site from the unweighted exterior distribution, which
may have an atom (in particular the zero Dirichlet ratio). -/
noncomputable def firstRatioDensity (E : ℝ) (ρ : ℝ → ℝ≥0∞) (μ : Measure ℝ) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |s⁻¹| * exteriorDensity E ρ μ s⁻¹

theorem firstRatioDensity_measurable (E : ℝ) {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ)
    (μ : Measure ℝ) [SFinite μ] : Measurable (firstRatioDensity E ρ μ) := by
  exact (ENNReal.measurable_ofReal.comp (measurable_abs.comp measurable_inv)).mul
    ((exteriorDensity_measurable E hρ μ).comp measurable_inv)

theorem firstRatio_pairing (E : ℝ) {ρ g : ℝ → ℝ≥0∞} (hρ : Measurable ρ) (hg : Measurable g)
    (μ : Measure ℝ) [SFinite μ] :
    (∫⁻ u, ratioTest E ρ g u ∂μ) = ∫⁻ s, firstRatioDensity E ρ μ s * g s := by
  let F := fun u s : ℝ => ENNReal.ofReal |s⁻¹| * ρ (E-u-s⁻¹) * g s
  have hm : Measurable (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  calc
    _ = ∫⁻ u, ∫⁻ s, F u s ∂volume ∂μ := lintegral_congr (fun u => weighted_ratio_step (E-u) ρ g)
    _ = ∫⁻ s, ∫⁻ u, F u s ∂μ ∂volume := lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro s
      calc
        _ = ∫⁻ u, (ENNReal.ofReal |s⁻¹| * g s) * ρ (E-u-s⁻¹) ∂μ := by
          apply lintegral_congr
          intro u
          unfold F
          ac_rfl
        _ = _ := by
          rw [lintegral_const_mul]
          · unfold firstRatioDensity exteriorDensity
            ac_rfl
          · fun_prop

theorem ratioTest_iterate_measurable (E : ℝ) {ρ g : ℝ → ℝ≥0∞}
    (hρ : Measurable ρ) (hg : Measurable g) (n : ℕ) :
    Measurable ((ratioTest E ρ)^[n] g) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ratioTest_measurable E hρ ih

/-- Integration of the d=n+1 independent potentials between the two sites.
Both boundary ratio laws are arbitrary. -/
theorem finite_gap_pairing (E : ℝ) {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ)
    [IsProbabilityMeasure (volume.withDensity ρ)] (μₗ μᵣ : Measure ℝ)
    [SFinite μₗ] [SFinite μᵣ] (n : ℕ) :
    (∫⁻ u, ∫⁻ v, ratioPath E (exteriorDensity E ρ μₗ) (n+1) v u
      ∂Measure.pi (fun _ => volume.withDensity ρ) ∂μᵣ) =
      ∫⁻ s, (ratioDensity E ρ)^[n] (firstRatioDensity E ρ μᵣ) s * exteriorDensity E ρ μₗ s := by
  have hl := exteriorDensity_measurable E hρ μₗ
  simp_rw [ratioPath_average E hρ hl (n+1), Function.iterate_succ_apply']
  rw [firstRatio_pairing E hρ (ratioTest_iterate_measurable E hρ hl n) μᵣ]
  exact weighted_ratio_iterate E hρ (firstRatioDensity_measurable E hρ μᵣ) hl n

end AndersonTransfer
