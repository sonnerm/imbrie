import imbrie.ext.anderson.weak_box.BoxConvolution
import imbrie.ext.anderson.weak_box.ReciprocalIsometry

/-! Identification of the nonnegative transfer densities with the operator on
complex L². The equality of representatives is almost everywhere in Lebesgue
measure. -/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

namespace AndersonTransfer.RatioOperator

/-- An extended-real density is finite almost everywhere. Its real values
give the indicated complex L² vector almost everywhere. -/
structure Represents (h : ℝ → ℝ≥0∞) (f : ComplexL2) : Prop where
  finite : ∀ᵐ s ∂volume, h s ≠ ∞
  value : ⇑f =ᵐ[volume] fun s => ((h s).toReal : ℂ)

private theorem reflected_product_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ] (E : ℝ) :
    MeasurePreserving (fun z : ℝ × ℝ => E-z.1-z.2) (μ.prod volume) volume := by
  have hm : Measurable (fun z : ℝ × ℝ => E-z.1-z.2) := by fun_prop
  refine ⟨hm, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS)]
  have hh (v : ℝ) : volume (Prod.mk v ⁻¹' ((fun z : ℝ × ℝ => E-z.1-z.2) ⁻¹' S)) = volume S :=
    (Measure.measurePreserving_sub_left volume (E-v)).measure_preimage hS.nullMeasurableSet
  simp only [hh, lintegral_const, measure_univ, mul_one]

/-- The L² Bochner average agrees with the pointwise integral of reflected
representatives. Test it on every set of finite Lebesgue measure. -/
theorem averaged_ae (μ : Measure ℝ) [IsProbabilityMeasure μ] (E : ℝ) (f : ComplexL2) :
    ⇑(Box.averaged μ E f) =ᵐ[volume] fun s => ∫ v, f (E-v-s) ∂μ := by
  let F := fun z : ℝ × ℝ => f (E-z.1-z.2)
  have hF : MemLp F 2 (μ.prod volume) :=
    (Lp.memLp f).comp_measurePreserving (reflected_product_preserving μ E)
  have hloc (S : Set ℝ) (ht : volume S < ∞) : Integrable F (μ.prod (volume.restrict S)) := by
    let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr ht.ne
    apply MemLp.integrable (q := 2) (by norm_num)
    apply hF.mono_measure
    conv_lhs => rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
    exact Measure.restrict_le_self
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro S _ ht
    exact integrableOn_Lp_of_measure_ne_top _ (by norm_num) ht.ne
  · intro S _ ht
    exact (hloc S ht).integral_prod_right
  · intro S hS ht
    let g := indicatorConstLp 2 hS ht.ne (1 : ℂ)
    rw [← L2.inner_indicatorConstLp_one hS ht.ne]
    change inner (𝕜 := ℂ) g (Box.averaged μ E f) = _
    rw [Box.averaged_apply, ← integral_inner (Box.integrable_reflected μ E f)]
    calc
      _ = ∫ v, (∫ s in S, f (E-v-s)) ∂μ := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro v
        change inner (𝕜 := ℂ) (indicatorConstLp 2 hS ht.ne (1 : ℂ)) (Box.reflected E v f) = _
        rw [L2.inner_indicatorConstLp_one]
        exact integral_congr_ae (ae_restrict_of_ae (Box.reflected_ae E v f))
      _ = _ := integral_integral_swap (hloc S ht)

private theorem slices_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (E : ℝ) (f : ComplexL2) :
    ∀ᵐ s ∂volume, Integrable (fun v => f (E-v-s)) μ := by
  let F := fun z : ℝ × ℝ => f (E-z.1-z.2)
  have hF : MemLp F 2 (μ.prod volume) :=
    (Lp.memLp f).comp_measurePreserving (reflected_product_preserving μ E)
  have hsq : Integrable (fun z => ‖F z‖^2) (μ.prod volume) :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  filter_upwards [hsq.prod_left_ae] with s hs
  have hm : Measurable (fun v => f (E-v-s)) := (Lp.stronglyMeasurable f).measurable.comp (by fun_prop)
  exact ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hs).integrable (by norm_num)

/-- The ordinary reflected convolution of an extended-real input. -/
def reflectedDensity (E : ℝ) (ρ h : ℝ → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ u, h u * ρ (E-u-s)

private theorem density_substitution (μ : Measure ℝ) (E s : ℝ)
    {ρ h : ℝ → ℝ≥0∞} (hμ : μ = volume.withDensity ρ) (hρ : Measurable ρ) (hh : Measurable h) :
    reflectedDensity E ρ h s = ∫⁻ v, h (E-v-s) ∂μ := by
  have hmshift : Measurable (fun v : ℝ => h (E-v-s)) := hh.comp (by fun_prop)
  rw [hμ, lintegral_withDensity_eq_lintegral_mul volume hρ hmshift]
  let G := fun u => h u * ρ (E-u-s)
  have hm : Measurable G := hh.mul (hρ.comp (by fun_prop))
  have ht := (Measure.measurePreserving_sub_left volume (E-s)).lintegral_comp hm
  change (∫⁻ u, G u) = _
  rw [← ht]
  apply lintegral_congr
  intro v
  change h (E-s-v) * ρ (E-(E-s-v)-s) = ρ v * h (E-v-s)
  rw [show E-(E-s-v)-s = v by ring, show E-s-v = E-v-s by ring, mul_comm]

/-- The density of an averaged translate has the indicated L² representative. -/
theorem averaged_represents (μ : Measure ℝ) [IsProbabilityMeasure μ] (E : ℝ)
    {ρ h : ℝ → ℝ≥0∞} {f : ComplexL2} (hμ : μ = volume.withDensity ρ)
    (hρ : Measurable ρ) (hh : Measurable h) (hr : Represents h f) :
    Represents (reflectedDensity E ρ h) (Box.averaged μ E f) := by
  have hac : μ ≪ volume := hμ ▸ withDensity_absolutelyContinuous _ _
  have pull (s : ℝ) : Tendsto (fun v : ℝ => E-v-s) (ae μ) (ae volume) := by
    have hq := (Measure.measurePreserving_sub_left volume (E-s)).quasiMeasurePreserving.tendsto_ae
    have heq : (fun v : ℝ => E-v-s) = (fun v => E-s-v) := by funext v; ring
    rw [heq]
    exact hq.mono_left hac.ae_le
  have sliceEnorm (s : ℝ) :
      (fun v => ‖f (E-v-s)‖ₑ) =ᵐ[μ] fun v => h (E-v-s) := by
    filter_upwards [pull s hr.value, pull s hr.finite] with v hv hf
    rw [hv, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf]
  constructor
  · filter_upwards [slices_integrable μ E f] with s hi
    rw [density_substitution μ E s hμ hρ hh, ← lintegral_congr_ae (sliceEnorm s)]
    exact hi.2.ne
  · filter_upwards [averaged_ae μ E f] with s hs
    rw [hs, density_substitution μ E s hμ hρ hh]
    calc
      _ = ∫ v, ((h (E-v-s)).toReal : ℂ) ∂μ := integral_congr_ae (pull s hr.value)
      _ = _ := by
        have hfinite : ∀ᵐ v ∂μ, h (E-v-s) ≠ ∞ := pull s hr.finite
        have hmshift : Measurable (fun v : ℝ => h (E-v-s)) := hh.comp (by fun_prop)
        rw [integral_complex_ofReal, integral_toReal hmshift.aemeasurable
          (hfinite.mono fun _ hx => hx.lt_top)]

/-- A full weighted ratio step first averages and then applies the
Jacobian-weighted reciprocal. -/
theorem ratio_step (μ : Measure ℝ) [IsProbabilityMeasure μ] (E : ℝ)
    {ρ h : ℝ → ℝ≥0∞} {f : ComplexL2} (hμ : μ = volume.withDensity ρ)
    (hρ : Measurable ρ) (hh : Measurable h) (hr : Represents h f) :
    Represents (ratioDensity E ρ h) (reciprocalIsometry (Box.averaged μ E f)) := by
  have hav := averaged_represents μ E hμ hρ hh hr
  have hi := reciprocal_quasiMeasurePreserving.tendsto_ae
  constructor
  · filter_upwards [hi hav.finite] with s hs
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs
  · filter_upwards [reciprocalIsometry_apply_ae (Box.averaged μ E f), hi hav.value] with s hs hb
    change (Box.averaged μ E f) s⁻¹ = ((reflectedDensity E ρ h s⁻¹).toReal : ℂ) at hb
    change _ = ((ENNReal.ofReal |s⁻¹| * reflectedDensity E ρ h s⁻¹).toReal : ℂ)
    rw [hs, reciprocalRep, hb, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      Complex.ofReal_mul, Complex.real_smul]

/-- All densities obtained from a finite string of independent sites are
represented by the corresponding power of the L² transfer operator. -/
theorem ratio_iterate (μ : Measure ℝ) [IsProbabilityMeasure μ] (E : ℝ)
    {ρ h : ℝ → ℝ≥0∞} {f : ComplexL2} (hμ : μ = volume.withDensity ρ)
    (hρ : Measurable ρ) (hh : Measurable h) (hr : Represents h f) (n : ℕ) :
    Represents ((ratioDensity E ρ)^[n] h)
      ((fun g => reciprocalIsometry (Box.averaged μ E g))^[n] f) := by
  have hm (k : ℕ) : Measurable ((ratioDensity E ρ)^[k] h) := by
    induction k with
    | zero => exact hh
    | succ k ih => rw [Function.iterate_succ_apply']; exact ratioDensity_measurable E hρ ih
  induction n with
  | zero => exact hr
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ratio_step μ E hμ hρ (hm n) ih

end AndersonTransfer.RatioOperator
