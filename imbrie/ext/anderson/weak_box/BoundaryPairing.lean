import imbrie.ext.anderson.Uniform
import imbrie.ext.anderson.weak_box.BoxConvolution
import imbrie.ext.anderson.weak_box.ReciprocalIsometry
import imbrie.ext.anderson.weak_box.Contraction
import imbrie.ext.anderson.weak_box.BoxTransfer
import imbrie.ext.anderson.weak_box.FiniteRatioPairing

/-! Exterior-segment averages for the finite-interval Kunz--Souillard formula. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace AndersonTransfer.Boundary

/-- Average the density over the incoming exterior ratio. -/
def mixture (μ : Measure ℝ) (E : ℝ) (ρ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ u, ρ (E-u-s) ∂μ

theorem measurable_mixture (μ : Measure ℝ) [SFinite μ] (E : ℝ) {ρ : ℝ → ℝ} (hm : Measurable ρ) :
    Measurable (mixture μ E ρ) := by
  have h : Measurable (fun z : ℝ × ℝ => ρ (E-z.1-z.2)) := hm.comp (by fun_prop)
  exact h.stronglyMeasurable.integral_prod_left'.measurable

theorem mixture_nonneg (μ : Measure ℝ) (E : ℝ) {ρ : ℝ → ℝ} (h : ∀ u, 0 ≤ ρ u) (s : ℝ) :
    0 ≤ mixture μ E ρ s := integral_nonneg fun _ => h _

theorem mixture_dirac (E a : ℝ) {ρ : ℝ → ℝ} (s : ℝ) :
    mixture (Measure.dirac a) E ρ s = ρ (E-a-s) := by
  simp [mixture]

/-- Jensen in the exterior variable, followed by the translation-invariance of Lebesgue measure. -/
theorem mixture_sq_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (E : ℝ)
    {ρ : ℝ → ℝ} (hm : Measurable ρ) (hρ : MemLp ρ 2 volume) :
    MemLp (mixture μ E ρ) 2 volume ∧
    (∫ s, (mixture μ E ρ s)^2) ≤ ∫ s, (ρ s)^2 := by
  let G (z : ℝ × ℝ) := (ρ (E-z.1-z.2))^2
  have hGm : Measurable G := (hm.comp (show Measurable (fun z : ℝ × ℝ => E-z.1-z.2) by fun_prop)).pow_const _
  have htr (u : ℝ) : (∫ s, G (u,s)) = ∫ s, (ρ s)^2 :=
    integral_sub_left_eq_self (fun z => (ρ z)^2) volume (E-u)
  have hpos (u s : ℝ) : 0 ≤ G (u,s) := sq_nonneg _
  have hG : Integrable G (μ.prod volume) := by
    apply (integrable_prod_iff hGm.aestronglyMeasurable).mpr
    constructor
    · apply Eventually.of_forall
      intro u
      exact ((Measure.measurePreserving_sub_left volume (E-u)).integrable_comp
        hρ.integrable_sq.aestronglyMeasurable).mpr hρ.integrable_sq
    · simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos _ _), htr] using
        (integrable_const (μ := μ) (∫ s, (ρ s)^2))
  have hpoint : ∀ᵐ s ∂volume, (mixture μ E ρ s)^2 ≤ ∫ u, G (u,s) ∂μ := by
    filter_upwards [hG.prod_left_ae] with s hs
    have hm' : Measurable (fun u : ℝ => ρ (E-u-s)) := hm.comp (by fun_prop)
    have hslice := (memLp_two_iff_integrable_sq hm'.aestronglyMeasurable).mpr hs
    have hv := ProbabilityTheory.variance_nonneg (fun u => ρ (E-u-s)) μ
    rw [ProbabilityTheory.variance_eq_sub hslice] at hv
    exact sub_nonneg.mp hv
  have hfm : AEStronglyMeasurable (mixture μ E ρ) volume := (measurable_mixture μ E hm).aestronglyMeasurable
  have hfi : Integrable (fun s => (mixture μ E ρ s)^2) volume := by
    apply hG.integral_prod_right.mono' (hfm.pow 2)
    filter_upwards [hpoint] with s hs
    simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (mixture μ E ρ s))] using hs
  refine ⟨(memLp_two_iff_integrable_sq hfm).mpr hfi, (integral_mono_ae hfi hG.integral_prod_right hpoint).trans_eq ?_⟩
  calc
    _ = ∫ u, ∫ s, G (u,s) ∂volume ∂μ := (integral_integral_swap hG).symm
    _ = _ := by simp only [htr, integral_const, probReal_univ, one_smul]

/-- The actual finite-volume repository density, as a real-valued function. -/
def boxReal (W s : ℝ) : ℝ := Anderson.boxDensity W s

theorem boxReal_indicator {W : ℝ} (hW : 0 < W) :
    boxReal W = (Icc (-W) W).indicator (fun _ => 1 / (2*W)) := by
  funext s
  by_cases h : |s| ≤ W
  · simp [boxReal, Anderson.boxDensity, hW.le, h, abs_le.mp h]
  · have hs : s ∉ Icc (-W) W := fun hi => h (abs_le.mpr hi)
    simp [boxReal, Anderson.boxDensity, h, hs]

theorem boxReal_measurable (W : ℝ) : Measurable (boxReal W) :=
  NNReal.continuous_coe.measurable.comp (Anderson.measurable_boxDensity W)

theorem boxReal_memLp {W : ℝ} (hW : 0 < W) : MemLp (boxReal W) 2 volume := by
  rw [boxReal_indicator hW]
  exact memLp_indicator_const _ measurableSet_Icc.nullMeasurableSet _ (.inr isCompact_Icc.measure_lt_top.ne)

theorem boxReal_integral_sq {W : ℝ} (hW : 0 < W) :
    (∫ s, (boxReal W s)^2) = 1/(2*W) := by
  have h (s : ℝ) : (boxReal W s)^2 = (Icc (-W) W).indicator (fun _ => (1/(2*W))^2) s := by
    rw [boxReal_indicator hW]
    by_cases hs : s ∈ Icc (-W) W <;> simp [hs]
  simp_rw [h]
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
    max_eq_left (by linarith), smul_eq_mul]
  field_simp
  ring


/-- The density used for the operator average gives the repository's site law exactly. -/
theorem boxLaw_eq_repository {W : ℝ} (hW : 0 < W) :
    Box.boxLaw W = Anderson.boxLaw W := by
  have hρ : (fun s => (Anderson.boxDensity W s : ℝ≥0∞)) =
      (Icc (-W) W).indicator (fun _ => ENNReal.ofReal (1/(2*W))) := by
    funext s
    by_cases h : |s| ≤ W
    · simp [Anderson.boxDensity, h, abs_le.mp h, ENNReal.ofReal]
    · have hs : s ∉ Icc (-W) W := fun hi => h (abs_le.mpr hi)
      simp [Anderson.boxDensity, h, hs]
  rw [Box.boxLaw, ProbabilityTheory.cond, Anderson.boxLaw, hρ,
    withDensity_indicator measurableSet_Icc, withDensity_const, Real.volume_Icc,
    one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 3
  ring

/-- Real-valued representatives viewed as vectors of complex L². -/
def asComplexL2 (f : ℝ → ℝ) (hf : MemLp f 2 volume) : ComplexL2 :=
  (hf.ofReal (K := ℂ)).toLp (fun s => (f s : ℂ))

theorem asComplexL2_ae (f : ℝ → ℝ) (hf : MemLp f 2 volume) :
    ⇑(asComplexL2 f hf) =ᵐ[volume] fun s => (f s : ℂ) := MemLp.coeFn_toLp _

theorem asComplexL2_norm_sq (f : ℝ → ℝ) (hf : MemLp f 2 volume) :
    ‖asComplexL2 f hf‖^2 = ∫ s, (f s)^2 := by
  have he : inner (𝕜 := ℂ) (asComplexL2 f hf) (asComplexL2 f hf) = ((∫ s, (f s)^2 : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [asComplexL2_ae f hf] with s hs
    rw [hs, inner_self_eq_norm_sq_to_K, Complex.norm_real, Real.norm_eq_abs]
    change ((|f s| : ℝ) : ℂ)^2 = ((f s ^ 2 : ℝ) : ℂ)
    rw [← Complex.ofReal_pow, sq_abs]
  simpa using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (asComplexL2 f hf)).trans (congrArg Complex.re he)

theorem mixture_norm_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (E : ℝ) {ρ : ℝ → ℝ}
    (hm : Measurable ρ) (hρ : MemLp ρ 2 volume) :
    ‖asComplexL2 (mixture μ E ρ) (mixture_sq_bound μ E hm hρ).1‖ ≤ ‖asComplexL2 ρ hρ‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact (asComplexL2_norm_sq _ _).trans_le ((mixture_sq_bound μ E hm hρ).2.trans_eq (asComplexL2_norm_sq _ _).symm)

def boxBoundary (μ : Measure ℝ) [IsProbabilityMeasure μ] (E W : ℝ) (hW : 0 < W) : ComplexL2 :=
  asComplexL2 (mixture μ E (boxReal W)) (mixture_sq_bound μ E (boxReal_measurable W) (boxReal_memLp hW)).1

theorem boxBoundary_ae (μ : Measure ℝ) [IsProbabilityMeasure μ] (E W : ℝ) (hW : 0 < W) :
    ⇑(boxBoundary μ E W hW) =ᵐ[volume] fun s => (mixture μ E (boxReal W) s : ℂ) :=
  asComplexL2_ae _ _

theorem boxBoundary_norm (μ : Measure ℝ) [IsProbabilityMeasure μ] (E W : ℝ) (hW : 0 < W) :
    ‖boxBoundary μ E W hW‖ ≤ Real.sqrt (1 / (2*W)) := by
  apply Real.le_sqrt_of_sq_le
  exact (asComplexL2_norm_sq _ _).trans_le ((mixture_sq_bound μ E
    (boxReal_measurable W) (boxReal_memLp hW)).2.trans_eq (boxReal_integral_sq hW))

/-- At distance n+1, the exterior laws can be arbitrary and can each be a point mass. -/
theorem pairing_norm_le (μₗ μᵣ : Measure ℝ) [IsProbabilityMeasure μₗ] [IsProbabilityMeasure μᵣ]
    (E W κ : ℝ) (hW : 0 < W) (hκ : 0 ≤ κ) (T : ComplexL2 → ComplexL2)
    (n : ℕ) (iterate : ∀ f, ‖T^[n] f‖ ≤ κ^(n/2) * ‖f‖) :
    ‖inner (𝕜 := ℂ) (boxBoundary μₗ E W hW)
      (T^[n] (reciprocalIsometry (boxBoundary μᵣ E W hW)))‖ ≤ (1 / (2*W)) * κ^(n/2) := by
  let r := Real.sqrt (1/(2*W))
  let f := boxBoundary μₗ E W hW
  let g := boxBoundary μᵣ E W hW
  have hfg := iterate (reciprocalIsometry g)
  rw [LinearIsometryEquiv.norm_map] at hfg
  calc
    _ ≤ ‖f‖ * ‖T^[n] (reciprocalIsometry g)‖ := norm_inner_le_norm _ _
    _ ≤ r * (κ^(n/2) * r) := mul_le_mul (boxBoundary_norm μₗ E W hW)
      (hfg.trans (mul_le_mul_of_nonneg_left (boxBoundary_norm μᵣ E W hW) (pow_nonneg hκ _)))
      (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [show r * (κ^(n/2) * r) = r^2 * κ^(n/2) by ring, Real.sq_sqrt (by positivity)]

/-- Energy integration contributes the real length 2W+4 of the spectral interval. -/
theorem energy_prefactor_bound (F : ℝ → ℂ) (W κ : ℝ) (hW : 0 < W) (n : ℕ)
    (h : ∀ E ∈ Icc (-(W+2)) (W+2), ‖F E‖ ≤ (1/(2*W)) * κ^(n/2)) :
    ‖∫ E in Icc (-(W+2)) (W+2), F E‖ ≤ ((2*W+4)/(2*W)) * κ^(n/2) := by
  apply (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top h).trans_eq
  rw [Real.volume_real_Icc, max_eq_left (by linarith)]
  ring


/-- The nonnegative kernel seen by the ratio recursion is the pointwise exterior average. -/
theorem box_mixture_lintegral (μ : Measure ℝ) [IsProbabilityMeasure μ] (E W s : ℝ) (hW : 0 < W) :
    (∫⁻ u, (Anderson.boxDensity W (E-u-s) : ℝ≥0∞) ∂μ) =
      ENNReal.ofReal (mixture μ E (boxReal W) s) := by
  have hpos (z : ℝ) : 0 ≤ boxReal W z := (Anderson.boxDensity W z).coe_nonneg
  have hm : Measurable (fun u : ℝ => boxReal W (E-u-s)) :=
    (boxReal_measurable W).comp (by fun_prop)
  have hb (u : ℝ) : boxReal W (E-u-s) ≤ 1/(2*W) := by
    rw [boxReal_indicator hW]
    by_cases h : E-u-s ∈ Icc (-W) W <;> simp [h, hW.le]
  have hi : Integrable (fun u : ℝ => boxReal W (E-u-s)) μ := by
    apply (integrable_const (1/(2*W))).mono' hm.aestronglyMeasurable
    apply Eventually.of_forall
    intro u
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos _)] using hb u
  rw [mixture, ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun u => hpos (E-u-s))]
  apply lintegral_congr
  intro u
  exact ENNReal.ofReal_coe_nnreal.symm

theorem boxBoundary_represents_lintegral (μ : Measure ℝ) [IsProbabilityMeasure μ] (E W : ℝ)
    (hW : 0 < W) :
    ∀ᵐ s : ℝ ∂volume,
      (∫⁻ u, (Anderson.boxDensity W (E-u-s) : ℝ≥0∞) ∂μ) ≠ ∞ ∧
      boxBoundary μ E W hW s =
        (((∫⁻ u, (Anderson.boxDensity W (E-u-s) : ℝ≥0∞) ∂μ).toReal : ℝ) : ℂ) := by
  filter_upwards [boxBoundary_ae μ E W hW] with s hs
  have hn : 0 ≤ mixture μ E (boxReal W) s :=
    mixture_nonneg μ E (fun z => (Anderson.boxDensity W z).coe_nonneg) s
  rw [box_mixture_lintegral μ E W s hW, ENNReal.toReal_ofReal hn]
  exact ⟨ENNReal.ofReal_ne_top, hs⟩


theorem lintegral_product_eq_inner {p q : ℝ → ℝ≥0∞} {f g : ComplexL2}
    (hp : ∀ᵐ s : ℝ ∂volume, p s ≠ ∞ ∧ f s = ((p s).toReal : ℂ))
    (hq : ∀ᵐ s : ℝ ∂volume, q s ≠ ∞ ∧ g s = ((q s).toReal : ℂ)) :
    (∫⁻ s, p s * q s) = ENNReal.ofReal (inner (𝕜 := ℂ) f g).re := by
  let k (s : ℝ) := (inner (𝕜 := ℂ) (f s) (g s)).re
  have hi := L2.integrable_inner (𝕜 := ℂ) f g
  have hk : Integrable k volume := (RCLike.reCLM (K := ℂ)).integrable_comp hi
  have hreal : ∀ᵐ s : ℝ ∂volume, k s = (p s).toReal * (q s).toReal := by
    filter_upwards [hp, hq] with s hs ht
    change (inner (𝕜 := ℂ) (f s) (g s)).re = _
    simp [hs.2, ht.2, Complex.mul_re, mul_comm]
  have hnon : 0 ≤ᵐ[volume] k := by
    filter_upwards [hreal] with s hs
    rw [Pi.zero_apply, hs]
    positivity
  have he : ∫ s, k s = (inner (𝕜 := ℂ) f g).re := by
    rw [L2.inner_def]
    exact integral_re hi
  rw [← he, ofReal_integral_eq_lintegral_ofReal hk hnon]
  apply lintegral_congr_ae
  filter_upwards [hp, hq, hreal] with s hs ht hr
  rw [hr, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hs.1,
    ENNReal.ofReal_toReal ht.1]

abbrev siteDensity (W : ℝ) (s : ℝ) : ℝ≥0∞ := Anderson.boxDensity W s

theorem siteDensity_measurable (W : ℝ) : Measurable (siteDensity W) :=
  (Anderson.measurable_boxDensity W).coe_nnreal_ennreal

theorem firstRatioBoundary_represents (μ : Measure ℝ) [IsProbabilityMeasure μ] (E W : ℝ)
    (hW : 0 < W) :
    ∀ᵐ s : ℝ ∂volume, firstRatioDensity E (siteDensity W) μ s ≠ ∞ ∧
      reciprocalIsometry (boxBoundary μ E W hW) s =
        ((firstRatioDensity E (siteDensity W) μ s).toReal : ℂ) := by
  have h := reciprocal_quasiMeasurePreserving.tendsto_ae
    (boxBoundary_represents_lintegral μ E W hW)
  filter_upwards [h, reciprocalIsometry_apply_ae (boxBoundary μ E W hW)] with s hs hj
  change (exteriorDensity E (siteDensity W) μ s⁻¹ ≠ ∞ ∧ _) at hs
  unfold firstRatioDensity
  constructor
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs.1
  · rw [hj, reciprocalRep, hs.2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    simp [Complex.real_smul, exteriorDensity, siteDensity]

theorem box_pairing_norm_le (μₗ μᵣ : Measure ℝ) [IsProbabilityMeasure μₗ] [IsProbabilityMeasure μᵣ]
    (E W : ℝ) (hW : 0 < W) (n : ℕ) :
    ‖inner (𝕜 := ℂ) (boxBoundary μₗ E W hW)
      ((⇑(boxTransfer W E hW))^[n] (reciprocalIsometry (boxBoundary μᵣ E W hW)))‖ ≤
        (1/(2*W)) * (boxKappa W)^(n/2) :=
  pairing_norm_le μₗ μᵣ E W (boxKappa W) hW (boxKappa_bounds W hW).1.le
    (boxTransfer W E hW) n (boxTransfer_iterate W E hW n)

/-- Integration of a nonnegative finite-gap estimate along the full spectral interval. -/
theorem box_energy_lintegral (F : ℝ → ℝ≥0∞) (W : ℝ) (hW : 0 < W) (n : ℕ)
    (h : ∀ E ∈ Icc (-(W+2)) (W+2), F E ≤ ENNReal.ofReal ((1/(2*W)) * (boxKappa W)^(n/2))) :
    (∫⁻ E in Icc (-(W+2)) (W+2), F E) ≤ ENNReal.ofReal (((2*W+4)/(2*W)) * (boxKappa W)^(n/2)) := by
  have hk := (boxKappa_bounds W hW).1.le
  apply (setLIntegral_mono' measurableSet_Icc h).trans_eq
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring


/-- Any verified representative of the iterated ratio density gives the scalar gap estimate. -/
theorem box_gap_bound_of_represents (μₗ μᵣ : Measure ℝ) [IsProbabilityMeasure μₗ] [IsProbabilityMeasure μᵣ]
    (E W : ℝ) (hW : 0 < W) (n : ℕ)
    (hr : let density := (ratioDensity E (siteDensity W))^[n] (firstRatioDensity E (siteDensity W) μᵣ)
          let vector := (⇑(boxTransfer W E hW))^[n] (reciprocalIsometry (boxBoundary μᵣ E W hW))
          ∀ᵐ s : ℝ ∂volume, density s ≠ ∞ ∧ vector s = ((density s).toReal : ℂ)) :
    (∫⁻ s, (ratioDensity E (siteDensity W))^[n] (firstRatioDensity E (siteDensity W) μᵣ) s *
      exteriorDensity E (siteDensity W) μₗ s) ≤ ENNReal.ofReal ((1/(2*W)) * (boxKappa W)^(n/2)) := by
  let p := exteriorDensity E (siteDensity W) μₗ
  let q := (ratioDensity E (siteDensity W))^[n] (firstRatioDensity E (siteDensity W) μᵣ)
  let f := boxBoundary μₗ E W hW
  let g := (⇑(boxTransfer W E hW))^[n] (reciprocalIsometry (boxBoundary μᵣ E W hW))
  have hp : ∀ᵐ s : ℝ ∂volume, p s ≠ ∞ ∧ f s = ((p s).toReal : ℂ) :=
    boxBoundary_represents_lintegral μₗ E W hW
  change (∫⁻ s, q s * p s) ≤ _
  have hmul : (fun s => q s * p s) = fun s => p s * q s := funext fun s => mul_comm _ _
  rw [hmul, lintegral_product_eq_inner hp hr]
  exact ENNReal.ofReal_le_ofReal ((Complex.re_le_norm (inner (𝕜 := ℂ) f g)).trans (box_pairing_norm_le μₗ μᵣ E W hW n))

end AndersonTransfer.Boundary
