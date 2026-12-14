import imbrie.TDKernel
import imbrie.AEUniformKernel

/-!
# PZ · Fourier moments of any smooth cutoff inverse and operator-norm bounds for divided differences

Analytic core for Brief CJ (`fables_opinion.md` §275):
* Generalizes `TJ.kχ` and `TJ.rep` (`imbrie/TJExistence.lean`) from one fixed cutoff to **every**
  `χ : ImbrieModel.Birth.Stage.Cutoff`: `((χ.fδ 1 x : ℝ) : ℂ) = ∫ t, kχ χ t * exp(i t x)`.
* Proves `kχ_moment_integrable`: `t ↦ |t|^m ‖kχ χ t‖` is integrable on `ℝ` for every `m : ℕ`,
  giving explicit finite moments `c0 χ`, `c1 χ`, `c2 χ` and `Ksh χ = max (c0 χ) (max (8 c1 χ) (8 c2 χ))`.
* Differentiates the Fourier representation twice (`rep1`, `rep2`) via parametric integration,
  obtaining `TD.fourier_criterion` bounds for `χ.fδ 1`, `deriv (χ.fδ 1)`, and `deriv (deriv (χ.fδ 1))`.
* Proves the Hermite–Genocchi simplex representation `second_integral` for `RecordStage.second`
  at all triples `(x, y, z) ∈ ℝ³` (including coincident nodes), complementing `AE.Kernel.first_integral`.
* Integrates the resulting convex combinations of energies `(1 - α) g₀ + α g₁` and
  `(1 - α) g₁ + α (1 - β) g₀ + α β g₂` to obtain dimension-free operator-norm bounds on `Matrix n n ℂ`
  for 0th, 1st, and 2nd divided differences of `χ.fδ δ` (`schur0_bound`, `schur1_bound`, `schur2_bound`),
  plus the diagonal-commutator multiplier bound `diagDiff_bound`.
-/

noncomputable section

open MeasureTheory Complex FourierTransform
open scoped Matrix.Norms.L2Operator

namespace PZ

open ImbrieModel.Birth.Stage ImbrieModel.RecordStage

/-! ## 1. Fourier kernel and moments of an arbitrary `Cutoff` -/

/-- Smooth plateau `1 - χ(x)`: equals `1` on `[-1, 1]` and vanishes on `|x| ≥ 2`. -/
def plat (χ : Cutoff) (x : ℝ) : ℝ := 1 - χ.χ x

lemma plat_contDiff (χ : Cutoff) : ContDiff ℝ (⊤ : ℕ∞) (plat χ) :=
  contDiff_const.sub χ.smooth

lemma plat_eq_one (χ : Cutoff) {x : ℝ} (hx : |x| ≤ 1) : plat χ x = 1 := by
  simp [plat, χ.zero x hx]

lemma plat_eq_zero (χ : Cutoff) {x : ℝ} (hx : 2 ≤ |x|) : plat χ x = 0 := by
  simp [plat, χ.one x hx]

/-- `x ↦ 1 - χ(2π x)` as a complex-valued test function. -/
def Φ (χ : Cutoff) (x : ℝ) : ℂ := (plat χ (2 * Real.pi * x) : ℂ)

lemma Φ_contDiff (χ : Cutoff) : ContDiff ℝ (⊤ : ℕ∞) (Φ χ) :=
  ofRealCLM.contDiff.comp ((plat_contDiff χ).comp (by fun_prop))

lemma Φ_compact (χ : Cutoff) : HasCompactSupport (Φ χ) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 1)
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
  have h2 : 2 ≤ |2 * Real.pi * x| := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc (2 : ℝ) ≤ 2 * 3 * 1 := by norm_num
      _ ≤ 2 * Real.pi * |x| :=
        mul_le_mul (mul_le_mul_of_nonneg_left Real.pi_gt_three.le (by norm_num))
          hx.le zero_le_one (by positivity)
  simp [Φ, plat_eq_zero χ h2]

/-- `Φ χ` packaged in the Schwartz space `𝓢(ℝ, ℂ)`. -/
def Φs (χ : Cutoff) : SchwartzMap ℝ ℂ := (Φ_compact χ).toSchwartzMap (Φ_contDiff χ)

/-- Schwartz Fourier transform `ψ χ` satisfying `∫ ψ χ s · e^{isx} ds = 1 - χ(x)`. -/
def ψ (χ : Cutoff) : SchwartzMap ℝ ℂ := 𝓕 (Φs χ)

lemma ψ_rep (χ : Cutoff) (x : ℝ) : ∫ s, ψ χ s * cexp (I * s * x) = plat χ x := by
  have h := congrArg (fun F : SchwartzMap ℝ ℂ => F (x / (2 * Real.pi)))
    (FourierTransform.fourierInv_fourier_eq (F := SchwartzMap ℝ ℂ) (Φs χ))
  simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
  have e : Φs χ (x / (2 * Real.pi)) = plat χ x := by
    change Φ χ _ = _
    simp only [Φ]
    congr 2
    field_simp
  rw [e] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul, ψ, RCLike.inner_apply, conj_trivial]
  rw [mul_comm]
  congr 2
  push_cast
  field_simp

lemma ψ_integral (χ : Cutoff) : ∫ s, ψ χ s = 1 := by
  have h := ψ_rep χ 0
  simp only [ofReal_zero, mul_zero, exp_zero, mul_one] at h
  rw [h, plat_eq_one χ (by simp)]
  simp

/-- Signed indicator kernel `hk s t = -i (1_{(0,s]}(t) - 1_{(s,0]}(t))`. -/
def hk (s t : ℝ) : ℂ := -I * ((Set.Ioc 0 s).indicator 1 t - (Set.Ioc s 0).indicator 1 t)

lemma cexp_I_mul_norm (t x : ℝ) : ‖cexp (I * t * x)‖ = 1 := by
  rw [show I * (t : ℂ) * x = ((t * x : ℝ) : ℂ) * I by push_cast; ring]
  exact norm_exp_ofReal_mul_I _

lemma hk_integral (s x : ℝ) (hx : x ≠ 0) :
    ∫ t, hk s t * cexp (I * t * x) = (1 - cexp (I * s * x)) / x := by
  set e : ℝ → ℂ := fun t => cexp (I * t * x) with he
  have hec : Continuous e := by fun_prop
  have hpt : ∀ t, hk s t * e t =
      -I * ((Set.Ioc 0 s).indicator e t - (Set.Ioc s 0).indicator e t) := by
    intro t
    simp only [hk, Set.indicator, Pi.one_apply]
    split_ifs <;> ring
  refine (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_const_mul, integral_sub
    ((hec.integrableOn_Ioc).integrable_indicator measurableSet_Ioc)
    ((hec.integrableOn_Ioc).integrable_indicator measurableSet_Ioc),
    integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc]
  have hiv : (∫ t in Set.Ioc 0 s, e t) - (∫ t in Set.Ioc s 0, e t) = ∫ t in (0 : ℝ)..s, e t := rfl
  rw [hiv]
  have hx' : (I * x : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hx)
  have heq : ∫ t in (0 : ℝ)..s, e t = ∫ t in (0 : ℝ)..s, cexp ((I * x) * t) := by
    congr 1; ext t; rw [he]; ring_nf
  rw [heq, integral_exp_mul_complex hx']
  simp only [ofReal_zero, mul_zero, exp_zero]
  have hx'' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
  field_simp
  ring_nf

lemma hk_norm_le (s t : ℝ) : ‖hk s t‖ ≤ (Set.Icc (-|s|) |s|).indicator 1 t := by
  simp only [hk, Set.indicator, Set.mem_Ioc, Set.mem_Icc, Pi.one_apply, norm_mul, norm_neg,
    norm_I, one_mul]
  split_ifs with h1 h2 h3 h3 h2 h3 h3 <;> first
    | (exfalso; rcases abs_cases s with h | h <;> linarith [h1.1, h1.2, h2.1, h2.2])
    | (exfalso; rcases abs_cases s with h | h <;>
        first | linarith [h1.1, h1.2] | (apply h3; constructor <;> linarith [h1.1, h1.2]))
    | (exfalso; rcases abs_cases s with h | h <;>
        first | linarith [h2.1, h2.2] | (apply h3; constructor <;> linarith [h2.1, h2.2]))
    | simp

lemma hk_measurable : Measurable fun p : ℝ × ℝ => hk p.1 p.2 := by
  have h : (fun p : ℝ × ℝ => hk p.1 p.2) = fun p => -I *
      ({p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1}.indicator 1 p -
        {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ 0}.indicator 1 p) := by
    ext p
    simp only [hk, Set.indicator, Set.mem_Ioc, Set.mem_ofPred_eq, Pi.one_apply]
  rw [h]
  refine Measurable.const_mul (Measurable.sub ?_ ?_) _
  · exact measurable_one.indicator
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst))
  · exact measurable_one.indicator
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))

/-- Dominating function `|s|^m ‖ψ χ s‖ 1_{|t| ≤ |s|}` for the `m`-th moment of `kχ χ`. -/
def Bm (χ : Cutoff) (m : ℕ) (p : ℝ × ℝ) : ℝ :=
  (|p.1| ^ m * ‖ψ χ p.1‖) * {q : ℝ × ℝ | |q.2| ≤ |q.1|}.indicator 1 p

lemma Bm_slice (χ : Cutoff) (m : ℕ) (s t : ℝ) :
    Bm χ m (s, t) = (|s| ^ m * ‖ψ χ s‖) * (Set.Icc (-|s|) |s|).indicator 1 t := by
  simp only [Bm, Set.indicator, Set.mem_ofPred_eq, Set.mem_Icc, abs_le, Pi.one_apply]

lemma Bm_nonneg (χ : Cutoff) (m : ℕ) (p : ℝ × ℝ) : 0 ≤ Bm χ m p := by
  rw [show p = (p.1, p.2) from rfl, Bm_slice]
  exact mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (norm_nonneg _))
    (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

lemma Bm_integrable (χ : Cutoff) (m : ℕ) :
    Integrable (Bm χ m) ((volume : Measure ℝ).prod volume) := by
  have hm : AEStronglyMeasurable (Bm χ m) ((volume : Measure ℝ).prod volume) := by
    refine (Measurable.mul ?_ ?_).aestronglyMeasurable
    · exact ((continuous_abs.pow m).measurable.comp measurable_fst).mul
        (((ψ χ).continuous.norm.measurable).comp measurable_fst)
    · exact measurable_one.indicator (measurableSet_le
        (continuous_abs.measurable.comp measurable_snd)
        (continuous_abs.measurable.comp measurable_fst))
  rw [integrable_prod_iff hm]
  constructor
  · refine Filter.Eventually.of_forall fun s => ?_
    simp_rw [Bm_slice]
    exact ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc).const_mul _
  · have h : (fun s => ∫ t, ‖Bm χ m (s, t)‖) = fun s => 2 * (‖s‖ ^ (m + 1) * ‖ψ χ s‖) := by
      ext s
      have hnn : ∀ t, ‖Bm χ m (s, t)‖ = Bm χ m (s, t) := fun t =>
        Real.norm_of_nonneg (Bm_nonneg χ m (s, t))
      simp_rw [hnn, Bm_slice]
      rw [integral_const_mul]
      have hi : (Set.Icc (-|s|) |s|).indicator (1 : ℝ → ℝ) =
          (Set.Icc (-|s|) |s|).indicator (fun _ => (1 : ℝ)) := rfl
      rw [hi, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc,
        max_eq_left (by linarith [abs_nonneg s]), Real.norm_eq_abs]
      simp only [smul_eq_mul, mul_one, pow_succ]
      ring
    rw [h]
    exact ((ψ χ).integrable_pow_mul volume (m + 1)).const_mul 2

lemma G_integrable (χ : Cutoff) :
    Integrable (fun p : ℝ × ℝ => ψ χ p.1 * hk p.1 p.2) ((volume : Measure ℝ).prod volume) := by
  refine (Bm_integrable χ 0).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · exact (((ψ χ).continuous.measurable.comp measurable_fst).mul hk_measurable).aestronglyMeasurable
  · rw [norm_mul, show Bm χ 0 p = Bm χ 0 (p.1, p.2) from rfl, Bm_slice, pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_left (hk_norm_le p.1 p.2) (norm_nonneg _)

/-- The Fourier kernel `kχ χ` of `χ.fδ 1`, `((χ(x)/x : ℝ) : ℂ) = ∫ t, kχ χ t * e^{itx}`. -/
def kχ (χ : Cutoff) (t : ℝ) : ℂ := ∫ s, ψ χ s * hk s t

theorem kχ_integrable (χ : Cutoff) : Integrable (kχ χ) := (G_integrable χ).integral_prod_right

/-- Every polynomial moment `t ↦ |t|^m ‖kχ χ t‖` of `kχ χ` is integrable on `ℝ`. -/
theorem kχ_moment_integrable (χ : Cutoff) (m : ℕ) :
    Integrable fun t : ℝ => |t| ^ m * ‖kχ χ t‖ := by
  have hdom : Integrable (fun t : ℝ => ∫ s, Bm χ m (s, t)) volume :=
    (Bm_integrable χ m).integral_prod_right
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact ((continuous_abs.pow m).aestronglyMeasurable).mul (kχ_integrable χ).norm.aestronglyMeasurable
  · have hnn : 0 ≤ |t| ^ m * ‖kχ χ t‖ := by positivity
    rw [Real.norm_of_nonneg hnn]
    by_cases hs : Integrable (fun s => ψ χ s * hk s t) volume
    · have hBm_t : Integrable (fun s => Bm χ m (s, t)) volume := by
        simp_rw [Bm_slice]
        have hmeas_ind : Measurable fun s : ℝ => (Set.Icc (-|s|) |s|).indicator (1 : ℝ → ℝ) t := by
          have heq : (fun s : ℝ => (Set.Icc (-|s|) |s|).indicator (1 : ℝ → ℝ) t) =
              {s : ℝ | |t| ≤ |s|}.indicator 1 := by
            ext s; simp [Set.indicator, Set.mem_Icc, abs_le]
          rw [heq]
          exact measurable_one.indicator (measurableSet_le measurable_const continuous_abs.measurable)
        have hdom_s : Integrable (fun s : ℝ => |s| ^ m * ‖ψ χ s‖) volume := by
          refine ((ψ χ).integrable_pow_mul volume m).congr (Filter.Eventually.of_forall fun s => ?_)
          simp [Real.norm_eq_abs]
        refine hdom_s.mono'
          ((((continuous_abs.pow m).measurable.mul (ψ χ).continuous.norm.measurable).mul
            hmeas_ind).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun s => ?_)
        change ‖(|s| ^ m * ‖ψ χ s‖) * (Set.Icc (-|s|) |s|).indicator (1 : ℝ → ℝ) t‖ ≤
          |s| ^ m * ‖ψ χ s‖
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (norm_nonneg _))
          (Set.indicator_nonneg (f := (1 : ℝ → ℝ)) (fun _ _ => zero_le_one) _))]
        calc (|s| ^ m * ‖ψ χ s‖) * (Set.Icc (-|s|) |s|).indicator 1 t
            ≤ (|s| ^ m * ‖ψ χ s‖) * 1 := by
              gcongr
              by_cases hm : t ∈ Set.Icc (-|s|) |s| <;> simp [hm]
          _ = |s| ^ m * ‖ψ χ s‖ := mul_one _
      calc |t| ^ m * ‖kχ χ t‖
          ≤ |t| ^ m * ∫ s, ‖ψ χ s * hk s t‖ := by
            gcongr
            exact norm_integral_le_integral_norm _
        _ = ∫ s, |t| ^ m * ‖ψ χ s * hk s t‖ := (integral_const_mul _ _).symm
        _ ≤ ∫ s, Bm χ m (s, t) := by
            refine integral_mono (hs.norm.const_mul _) hBm_t fun s => ?_
            rw [Bm_slice, norm_mul]
            by_cases hts : t ∈ Set.Icc (-|s|) |s|
            · have hle : |t| ≤ |s| := abs_le.mpr hts
              have hp : |t| ^ m ≤ |s| ^ m := pow_le_pow_left₀ (abs_nonneg _) hle m
              have hk1 : ‖hk s t‖ ≤ 1 := (hk_norm_le s t).trans (by simp [hts])
              simp only [Set.indicator_of_mem hts, Pi.one_apply, mul_one]
              calc |t| ^ m * (‖ψ χ s‖ * ‖hk s t‖)
                  ≤ |s| ^ m * (‖ψ χ s‖ * 1) := by gcongr
                _ = |s| ^ m * ‖ψ χ s‖ := by ring
            · have hk0 : ‖hk s t‖ = 0 :=
                le_antisymm ((hk_norm_le s t).trans (by simp [hts])) (norm_nonneg _)
              simp [hts, hk0]
    · have hz : kχ χ t = 0 := integral_undef hs
      rw [hz, norm_zero, mul_zero]
      exact integral_nonneg fun s => Bm_nonneg χ m (s, t)

/-- Moment `c₀(χ) = ∫ ‖kχ χ t‖ dt`. -/
def c0 (χ : Cutoff) : ℝ := ∫ t, ‖kχ χ t‖
/-- Moment `c₁(χ) = ∫ |t| ‖kχ χ t‖ dt`. -/
def c1 (χ : Cutoff) : ℝ := ∫ t, |t| * ‖kχ χ t‖
/-- Moment `c₂(χ) = ∫ t² ‖kχ χ t‖ dt`. -/
def c2 (χ : Cutoff) : ℝ := ∫ t, t ^ 2 * ‖kχ χ t‖

/-- Explicit shell operator-norm constant of a cutoff `χ`:
`Ksh χ = max (c₀ χ) (max (8 c₁ χ) (8 c₂ χ))`. -/
def Ksh (χ : Cutoff) : ℝ := max (c0 χ) (max (8 * c1 χ) (8 * c2 χ))

theorem c0_nonneg (χ : Cutoff) : 0 ≤ c0 χ := integral_nonneg fun _ => norm_nonneg _
theorem c1_nonneg (χ : Cutoff) : 0 ≤ c1 χ := integral_nonneg fun _ => by positivity
theorem c2_nonneg (χ : Cutoff) : 0 ≤ c2 χ := integral_nonneg fun _ => by positivity
theorem Ksh_nonneg (χ : Cutoff) : 0 ≤ Ksh χ := (c0_nonneg χ).trans (le_max_left _ _)

/-! ## 2. Fourier representations of `χ.fδ 1`, `deriv (χ.fδ 1)`, and `deriv^[2] (χ.fδ 1)` -/

lemma rep0_ne_zero (χ : Cutoff) {x : ℝ} (hx : x ≠ 0) :
    ((χ.fδ 1 x : ℝ) : ℂ) = ∫ t, kχ χ t * cexp (I * t * x) := by
  set e : ℝ → ℂ := fun t => cexp (I * t * x) with he
  have hec : Continuous e := by fun_prop
  have hψe : Integrable fun s => ψ χ s * e s :=
    (ψ χ).integrable.mul_bdd hec.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (cexp_I_mul_norm t x).le)
  have h1 : ((χ.fδ 1 x : ℝ) : ℂ) = ∫ s, ψ χ s * ∫ t, hk s t * e t := by
    simp_rw [he, hk_integral _ x hx]
    have hrew : ∀ s, ψ χ s * ((1 - cexp (I * s * x)) / x) = (ψ χ s - ψ χ s * e s) / x :=
      fun s => by rw [he]; ring
    simp_rw [hrew]
    rw [integral_div, integral_sub (ψ χ).integrable hψe, ψ_integral χ]
    have hr := ψ_rep χ x
    rw [he] at *
    rw [hr]
    simp [Cutoff.fδ, plat]
  have hF : Integrable (Function.uncurry fun s t => ψ χ s * (hk s t * e t))
      ((volume : Measure ℝ).prod volume) := by
    have := (G_integrable χ).mul_bdd (hec.comp continuous_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => (cexp_I_mul_norm p.2 x).le)
    refine this.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, Function.comp_apply, mul_assoc]
  rw [h1]
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hF]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [kχ]
  rw [← integral_mul_const]
  congr 1; ext s; ring

/-- Fourier representation of `χ.fδ 1`. -/
theorem rep0 (χ : Cutoff) (x : ℝ) :
    ((χ.fδ 1 x : ℝ) : ℂ) = ∫ t, kχ χ t * cexp (I * t * x) := by
  rcases ne_or_eq x 0 with hx | rfl
  · exact rep0_ne_zero χ hx
  · have hcont : Continuous fun y : ℝ => ∫ t, kχ χ t * cexp (I * t * y) := by
      refine continuous_of_dominated (bound := fun t => ‖kχ χ t‖) (fun y => ?_)
        (fun y => Filter.Eventually.of_forall fun t => ?_) (kχ_integrable χ).norm
        (Filter.Eventually.of_forall fun t => by fun_prop)
      · exact (kχ_integrable χ).aestronglyMeasurable.mul
          (by fun_prop : Continuous fun t : ℝ => cexp (I * t * y)).aestronglyMeasurable
      · rw [norm_mul, cexp_I_mul_norm, mul_one]
    have hzero : ∀ᶠ y : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (∫ t, kχ χ t * cexp (I * t * (y : ℂ))) = 0 := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy
      rw [← rep0_ne_zero χ hy.1.ne', Cutoff.fδ, div_one,
        χ.zero y (by rw [abs_of_pos hy.1]; exact hy.2.le)]
      simp
    have hlim := ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).congr' hzero
    rw [tendsto_nhds_unique hlim tendsto_const_nhds]
    simp [Cutoff.fδ]

/-- Differentiating a real-valued Fourier integral once under the integral sign. -/
lemma fourier_deriv {g : ℝ → ℝ} (hg : Differentiable ℝ g) {k : ℝ → ℂ}
    (hk0 : Integrable k) (hk1 : Integrable fun t : ℝ => |t| * ‖k t‖)
    (hrep : ∀ x : ℝ, ((g x : ℝ) : ℂ) = ∫ t, k t * cexp (I * t * x)) (x₀ : ℝ) :
    ((deriv g x₀ : ℝ) : ℂ) = ∫ t, (I * t * k t) * cexp (I * t * x₀) := by
  let F : ℝ → ℝ → ℂ := fun x t => k t * cexp (I * t * x)
  let F' : ℝ → ℝ → ℂ := fun x t => (I * t * k t) * cexp (I * t * x)
  have hF_int : ∀ x : ℝ, Integrable (F x) volume := fun x =>
    hk0.mul_bdd (by fun_prop) (Filter.Eventually.of_forall fun t => (cexp_I_mul_norm t x).le)
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume := by
    have ht : Measurable fun t : ℝ => I * (t : ℂ) := by fun_prop
    exact (ht.aestronglyMeasurable.mul hk0.aestronglyMeasurable).mul
      (by fun_prop : Continuous fun t : ℝ => cexp (I * t * x₀)).aestronglyMeasurable
  have h_diff : ∀ t : ℝ, ∀ x ∈ (Set.univ : Set ℝ), HasDerivAt (F · t) (F' x t) x := by
    intro t x _
    have h1 : HasDerivAt (fun y : ℝ => I * (t : ℂ) * (y : ℂ)) (I * t * 1) x :=
      ofRealCLM.hasDerivAt.const_mul (I * (t : ℂ))
    have h2 : HasDerivAt (fun y : ℝ => cexp (I * t * y)) (cexp (I * t * x) * (I * t)) x := by
      simpa using h1.cexp
    have h3 := h2.const_mul (k t)
    refine h3.congr_deriv ?_
    dsimp [F']
    ring
  have h_bound : ∀ t : ℝ, ∀ x ∈ (Set.univ : Set ℝ), ‖F' x t‖ ≤ |t| * ‖k t‖ := by
    intro t x _
    dsimp [F']
    rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      cexp_I_mul_norm, mul_one]
  have hd_rhs : HasDerivAt (fun x : ℝ => ∫ t, F x t) (∫ t, F' x₀ t) x₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
      (Filter.Eventually.of_forall fun x => (hF_int x).aestronglyMeasurable)
      (hF_int x₀) hF'_meas (Filter.Eventually.of_forall h_bound) hk1
      (Filter.Eventually.of_forall h_diff)).2
  have hd_lhs : HasDerivAt (fun x : ℝ => ((g x : ℝ) : ℂ)) ((deriv g x₀ : ℝ) : ℂ) x₀ :=
    (ofRealCLM.hasFDerivAt.comp_hasDerivAt x₀ (hg x₀).hasDerivAt).congr_deriv (by simp)
  have heq : (fun x : ℝ => ((g x : ℝ) : ℂ)) = fun x : ℝ => ∫ t, F x t := funext hrep
  rw [heq] at hd_lhs
  exact hd_lhs.unique hd_rhs

lemma kχ1_integrable (χ : Cutoff) : Integrable fun t : ℝ => I * (t : ℂ) * kχ χ t := by
  refine (kχ_moment_integrable χ 1).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact (by fun_prop : Measurable fun t : ℝ => I * (t : ℂ)).aestronglyMeasurable.mul
      (kχ_integrable χ).aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, pow_one]

lemma kχ2_integrable (χ : Cutoff) : Integrable fun t : ℝ => -((t : ℂ) ^ 2) * kχ χ t := by
  refine (kχ_moment_integrable χ 2).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact (by fun_prop : Measurable fun t : ℝ => -((t : ℂ) ^ 2)).aestronglyMeasurable.mul
      (kχ_integrable χ).aestronglyMeasurable
  · rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs]

/-- Fourier representation of `deriv (χ.fδ 1)`. -/
theorem rep1 (χ : Cutoff) (x : ℝ) :
    ((deriv (χ.fδ 1) x : ℝ) : ℂ) = ∫ t, (I * t * kχ χ t) * cexp (I * t * x) := by
  have hs := ImbrieModel.AE.Kernel.unit_smooth χ
  have h1 : Integrable fun t : ℝ => |t| * ‖kχ χ t‖ := by
    simpa [pow_one] using kχ_moment_integrable χ 1
  exact fourier_deriv (hs.differentiable (by simp)) (kχ_integrable χ) h1 (rep0 χ) x

/-- Fourier representation of `deriv (deriv (χ.fδ 1))`. -/
theorem rep2 (χ : Cutoff) (x : ℝ) :
    ((deriv (deriv (χ.fδ 1)) x : ℝ) : ℂ) = ∫ t : ℝ, (-((t : ℂ) ^ 2) * kχ χ t) * cexp (I * t * x) := by
  have hs := ImbrieModel.AE.Kernel.unit_smooth χ
  have h1s : ContDiff ℝ (⊤ : ℕ∞) (deriv (χ.fδ 1)) := (contDiff_infty_iff_deriv.mp hs).2
  have hk2 : Integrable fun t : ℝ => |t| * ‖I * (t : ℂ) * kχ χ t‖ := by
    refine (kχ_moment_integrable χ 2).congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    ring
  have h := fourier_deriv (h1s.differentiable (by simp)) (kχ1_integrable χ) hk2 (rep1 χ) x
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  congr 1
  rw [show I * (t : ℂ) * (I * (t : ℂ) * kχ χ t) = (I * I) * (t : ℂ) ^ 2 * kχ χ t by ring,
    I_mul_I]
  ring

/-! ## 3. Hermite–Genocchi integral for `RecordStage.second` and scaling -/

/-- Hermite–Genocchi representation of the confluent second divided difference `second f x y z`
for all `(x, y, z) ∈ ℝ³` (including coincident nodes). -/
theorem second_integral (f : ℝ → ℝ) (hs : ContDiff ℝ (⊤ : ℕ∞) f) (x y z : ℝ) :
    second f x y z =
      ∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1,
        α * deriv (deriv f) (y + α * (z - y) + α * β * (x - z)) := by
  have h1s : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hs).2
  have h2s : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp h1s).2
  have hdf : Differentiable ℝ f := hs.differentiable (by simp)
  have hdd : Differentiable ℝ (deriv f) := h1s.differentiable (by simp)
  have hc1 : Continuous (deriv f) := h1s.continuous
  have hc2 : Continuous (deriv (deriv f)) := h2s.continuous
  unfold second
  split_ifs with hxz hxy
  · subst hxz; subst hxy
    simp only [sub_self, mul_zero, add_zero, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, one_mul, intervalIntegral.integral_mul_const]
    have hint : ∫ α in (0 : ℝ)..1, α = 1 / 2 := by
      have hd : ∀ α ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t ^ 2 / 2) α α := by
        intro α _
        exact (((hasDerivAt_id α).pow 2).div_const 2).congr_deriv (by dsimp only [id]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable _ _)]
      norm_num
    rw [hint]
    ring
  · subst hxz
    simp only [sub_self, mul_zero, add_zero, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, one_mul]
    have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hprod : ∀ α : ℝ, HasDerivAt (fun t : ℝ => t * deriv f (y + t * (x - y)))
        (deriv f (y + α * (x - y)) + (x - y) * (α * deriv (deriv f) (y + α * (x - y)))) α := by
      intro α
      have hcomp : HasDerivAt (fun t : ℝ => deriv f (y + t * (x - y)))
          (deriv (deriv f) (y + α * (x - y)) * (x - y)) α :=
        (hdd _).hasDerivAt.comp α (by simpa using ((hasDerivAt_id α).mul_const (x - y)).const_add y)
      exact ((hasDerivAt_id α).mul hcomp).congr_deriv (by dsimp only [id]; ring)
    have hi1 : IntervalIntegrable (fun α : ℝ => deriv f (y + α * (x - y))) volume 0 1 :=
      (hc1.comp (by fun_prop)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable
        (fun α : ℝ => (x - y) * (α * deriv (deriv f) (y + α * (x - y)))) volume 0 1 :=
      (continuous_const.mul (continuous_id.mul (hc2.comp (by fun_prop)))).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun α _ => hprod α) (hi1.add hi2)
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul,
      ← ImbrieModel.AE.Kernel.first_integral f hdf hc1 x y] at hftc
    simp only [one_mul, zero_mul, add_zero, add_sub_cancel] at hftc
    rw [div_eq_iff hxy']
    linarith
  · have hxz' : x - z ≠ 0 := sub_ne_zero.mpr hxz
    have hi_x : IntervalIntegrable (fun α : ℝ => deriv f (y + α * (x - y))) volume 0 1 :=
      (hc1.comp (by fun_prop)).intervalIntegrable 0 1
    have hi_z : IntervalIntegrable (fun α : ℝ => deriv f (y + α * (z - y))) volume 0 1 :=
      (hc1.comp (by fun_prop)).intervalIntegrable 0 1
    rw [ImbrieModel.AE.Kernel.first_integral f hdf hc1 x y,
      ImbrieModel.AE.Kernel.first_integral f hdf hc1 z y,
      ← intervalIntegral.integral_sub hi_x hi_z]
    have hstep : ∀ α : ℝ, deriv f (y + α * (x - y)) - deriv f (y + α * (z - y)) =
        (x - z) * ∫ β in (0 : ℝ)..1,
          α * deriv (deriv f) (y + α * (z - y) + α * β * (x - z)) := by
      intro α
      let p₁ := y + α * (x - y)
      let p₀ := y + α * (z - y)
      have hsub := first_sub (deriv f) p₁ p₀
      rw [ImbrieModel.AE.Kernel.first_integral (deriv f) hdd hc2 p₁ p₀] at hsub
      have hp : p₁ - p₀ = α * (x - z) := by dsimp [p₁, p₀]; ring
      rw [hp] at hsub
      rw [← hsub, mul_comm α (x - z), mul_assoc, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun β _ => ?_
      dsimp only [p₀]; ring_nf
    simp_rw [hstep, intervalIntegral.integral_const_mul]
    rw [mul_div_cancel_left₀ _ hxz']

/-- Scaling of `first (χ.fδ δ)`. -/
theorem first_fδ (χ : Cutoff) {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    first (χ.fδ δ) x y = (δ⁻¹) ^ 2 * first (χ.fδ 1) (x / δ) (y / δ) := by
  have hs := ImbrieModel.AE.Kernel.unit_smooth χ
  have h1s : ContDiff ℝ (⊤ : ℕ∞) (deriv (χ.fδ 1)) := (contDiff_infty_iff_deriv.mp hs).2
  have hdf1 : Differentiable ℝ (χ.fδ 1) := hs.differentiable (by simp)
  have hdi : ∀ u : ℝ, HasDerivAt (χ.fδ δ) ((δ⁻¹) ^ 2 * deriv (χ.fδ 1) (δ⁻¹ * u)) u := by
    intro u
    rw [ImbrieModel.AE.Kernel.scaled χ hδ]
    exact (((hdf1 _).hasDerivAt.comp u ((hasDerivAt_id u).const_mul δ⁻¹)).const_mul δ⁻¹).congr_deriv
      (by dsimp only [id]; ring)
  have hdδ : Differentiable ℝ (χ.fδ δ) := fun u => (hdi u).differentiableAt
  have hd_eq : deriv (χ.fδ δ) = fun u => (δ⁻¹) ^ 2 * deriv (χ.fδ 1) (δ⁻¹ * u) :=
    funext fun u => (hdi u).deriv
  have hcδ : Continuous (deriv (χ.fδ δ)) := by rw [hd_eq]; exact continuous_const.mul (h1s.continuous.comp (by fun_prop))
  rw [ImbrieModel.AE.Kernel.first_integral (χ.fδ δ) hdδ hcδ x y,
    ImbrieModel.AE.Kernel.first_integral (χ.fδ 1) hdf1 h1s.continuous (x / δ) (y / δ),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun α _ => ?_
  rw [hd_eq]
  dsimp only
  rw [show δ⁻¹ * (y + α * (x - y)) = y / δ + α * (x / δ - y / δ) by field_simp]

/-- Scaling of `second (χ.fδ δ)`. -/
theorem second_fδ (χ : Cutoff) {δ : ℝ} (hδ : 0 < δ) (x y z : ℝ) :
    second (χ.fδ δ) x y z = (δ⁻¹) ^ 3 * second (χ.fδ 1) (x / δ) (y / δ) (z / δ) := by
  have hne : δ ≠ 0 := hδ.ne'
  by_cases hxz : x = z
  · subst hxz
    have hs := ImbrieModel.AE.Kernel.unit_smooth χ
    have h1s : ContDiff ℝ (⊤ : ℕ∞) (deriv (χ.fδ 1)) := (contDiff_infty_iff_deriv.mp hs).2
    have hdi : ∀ u : ℝ, HasDerivAt (χ.fδ δ) ((δ⁻¹) ^ 2 * deriv (χ.fδ 1) (δ⁻¹ * u)) u := by
      intro u
      rw [ImbrieModel.AE.Kernel.scaled χ hδ]
      exact ((((hs.differentiable (by simp)) _).hasDerivAt.comp u
        ((hasDerivAt_id u).const_mul δ⁻¹)).const_mul δ⁻¹).congr_deriv
        (by dsimp only [id]; ring)
    have hd_eq : deriv (χ.fδ δ) = fun u => (δ⁻¹) ^ 2 * deriv (χ.fδ 1) (δ⁻¹ * u) :=
      funext fun u => (hdi u).deriv
    have hddi : ∀ u : ℝ, HasDerivAt (deriv (χ.fδ δ))
        ((δ⁻¹) ^ 3 * deriv (deriv (χ.fδ 1)) (δ⁻¹ * u)) u := by
      intro u
      rw [hd_eq]
      exact ((((h1s.differentiable (by simp)) _).hasDerivAt.comp u
        ((hasDerivAt_id u).const_mul δ⁻¹)).const_mul ((δ⁻¹) ^ 2)).congr_deriv
        (by dsimp only [id]; ring)
    by_cases hxy : x = y
    · subst hxy
      simp only [second, ↓reduceIte, (hddi x).deriv, show δ⁻¹ * x = x / δ by ring]
      ring
    · have hxyδ : x / δ ≠ y / δ := fun h => hxy ((div_left_inj' hne).mp h)
      simp only [second, ↓reduceIte, hxy, hxyδ, hd_eq, first_fδ χ hδ,
        show δ⁻¹ * x = x / δ by ring]
      field_simp
  · have hxzδ : x / δ ≠ z / δ := fun h => hxz ((div_left_inj' hne).mp h)
    simp only [second, hxz, hxzδ, ↓reduceIte, first_fδ χ hδ]
    field_simp

/-! ## 4. Dimension-free Schur bounds on `Matrix n n ℂ` -/

section MatrixBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma norm_schur_f1_le (χ : Cutoff) (e : n → ℝ) (Y : Matrix n n ℂ) :
    ‖TD.schur e (fun x => (χ.fδ 1 x : ℂ)) Y‖ ≤ c0 χ * ‖Y‖ :=
  TD.fourier_criterion e _ (kχ χ) (kχ_integrable χ) (rep0 χ) Y

lemma norm_schur_df1_le (χ : Cutoff) (e : n → ℝ) (Y : Matrix n n ℂ) :
    ‖TD.schur e (fun x => ((deriv (χ.fδ 1) x : ℝ) : ℂ)) Y‖ ≤ c1 χ * ‖Y‖ := by
  have h := TD.fourier_criterion e (fun x => ((deriv (χ.fδ 1) x : ℝ) : ℂ))
    (fun t : ℝ => I * (t : ℂ) * kχ χ t) (kχ1_integrable χ) (rep1 χ) Y
  have heq : (∫ t : ℝ, ‖I * (t : ℂ) * kχ χ t‖) = c1 χ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rwa [heq] at h

lemma norm_schur_ddf1_le (χ : Cutoff) (e : n → ℝ) (Y : Matrix n n ℂ) :
    ‖TD.schur e (fun x => ((deriv (deriv (χ.fδ 1)) x : ℝ) : ℂ)) Y‖ ≤ c2 χ * ‖Y‖ := by
  have h := TD.fourier_criterion e (fun x => ((deriv (deriv (χ.fδ 1)) x : ℝ) : ℂ))
    (fun t : ℝ => -((t : ℂ) ^ 2) * kχ χ t) (kχ2_integrable χ) (rep2 χ) Y
  have heq : (∫ t : ℝ, ‖-((t : ℂ) ^ 2) * kχ χ t‖) = c2 χ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rwa [heq] at h

/-- **0th divided difference (1 resolvent)**: dimension-free bound `c₀(χ) δ⁻¹ ‖Y‖`. -/
theorem schur0_bound (χ : Cutoff) {δ : ℝ} (hδ : 0 < δ) (g₀ : n → ℝ) (Y : Matrix n n ℂ) :
    ‖Matrix.of (fun u v => (χ.fδ δ (g₀ u - g₀ v) : ℂ) * Y u v)‖ ≤ c0 χ * δ⁻¹ * ‖Y‖ := by
  have hrew : Matrix.of (fun u v => (χ.fδ δ (g₀ u - g₀ v) : ℂ) * Y u v) =
      (δ⁻¹ : ℝ) • TD.schur (fun u => g₀ u / δ) (fun x => (χ.fδ 1 x : ℂ)) Y := by
    ext u v
    rw [ImbrieModel.AE.Kernel.scaled χ hδ]
    simp only [Matrix.of_apply, Matrix.smul_apply, TD.schur, Complex.real_smul]
    rw [show δ⁻¹ * (g₀ u - g₀ v) = g₀ u / δ - g₀ v / δ by ring]
    push_cast; ring
  rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
  calc δ⁻¹ * ‖TD.schur (fun u => g₀ u / δ) (fun x => (χ.fδ 1 x : ℂ)) Y‖
      ≤ δ⁻¹ * (c0 χ * ‖Y‖) := by gcongr; exact norm_schur_f1_le χ _ Y
    _ = c0 χ * δ⁻¹ * ‖Y‖ := by ring

/-- **1st divided difference (2 resolvents)**: dimension-free bound `c₁(χ) δ⁻² ‖Y‖`. -/
theorem schur1_bound (χ : Cutoff) {δ : ℝ} (hδ : 0 < δ) (g₁ g₀ : n → ℝ) (Y : Matrix n n ℂ) :
    ‖Matrix.of (fun u v => (first (χ.fδ δ) (g₁ u - g₁ v) (g₀ u - g₀ v) : ℂ) * Y u v)‖ ≤
      c1 χ * (δ⁻¹) ^ 2 * ‖Y‖ := by
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℂ _
  have hs := ImbrieModel.AE.Kernel.unit_smooth χ
  have h1s : ContDiff ℝ (⊤ : ℕ∞) (deriv (χ.fδ 1)) := (contDiff_infty_iff_deriv.mp hs).2
  have hdf1 : Differentiable ℝ (χ.fδ 1) := hs.differentiable (by simp)
  set h₁ : n → ℝ := fun u => g₁ u / δ
  set h₀ : n → ℝ := fun u => g₀ u / δ
  set F : ℝ → Matrix n n ℂ := fun α =>
    TD.schur (fun u => h₀ u + α * (h₁ u - h₀ u)) (fun x => ((deriv (χ.fδ 1) x : ℝ) : ℂ)) Y with hFdef
  set G : n → n → ℝ → Matrix n n ℂ := fun u v α =>
    (((deriv (χ.fδ 1) ((h₀ u - h₀ v) + α * ((h₁ u - h₁ v) - (h₀ u - h₀ v))) : ℝ) : ℂ) * Y u v) •
      Matrix.single u v (1 : ℂ) with hGdef
  have hGc : ∀ u v, Continuous (G u v) := fun u v => by
    dsimp [G]
    exact ((ofRealCLM.continuous.comp (h1s.continuous.comp (by fun_prop))).mul
      continuous_const).smul continuous_const
  have hFG : F = fun α => ∑ u, ∑ v, G u v α := by
    funext α; ext u v
    simp only [F, G, TD.schur, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul, ite_and]
    rw [Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (by simp),
      Finset.sum_eq_single v (fun b _ hb => by simp [hb]) (by simp)]
    simp only [↓reduceIte, mul_one]
    have he : h₀ u + α * (h₁ u - h₀ u) - (h₀ v + α * (h₁ v - h₀ v)) =
        (h₀ u - h₀ v) + α * ((h₁ u - h₁ v) - (h₀ u - h₀ v)) := by ring
    rw [he]
  have hS1 : Matrix.of (fun u v => (first (χ.fδ 1) (h₁ u - h₁ v) (h₀ u - h₀ v) : ℂ) * Y u v) =
      ∫ α in (0 : ℝ)..1, F α := by
    rw [hFG, intervalIntegral.integral_finsetSum (fun u _ =>
      Continuous.intervalIntegrable (continuous_finsetSum _ fun v _ => hGc u v) _ _)]
    have hrow : ∀ u, (∫ α in (0 : ℝ)..1, ∑ v, G u v α) = ∑ v, ∫ α in (0 : ℝ)..1, G u v α :=
      fun u => intervalIntegral.integral_finsetSum fun v _ => (hGc u v).intervalIntegrable _ _
    simp_rw [hrow, hGdef, intervalIntegral.integral_smul_const, intervalIntegral.integral_mul_const]
    ext u v
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul, ite_and]
    rw [Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (by simp),
      Finset.sum_eq_single v (fun b _ hb => by simp [hb]) (by simp)]
    simp only [↓reduceIte, mul_one, ImbrieModel.AE.Kernel.first_integral (χ.fδ 1) hdf1 h1s.continuous]
    rw [intervalIntegral.integral_ofReal]
  have hnorm1 : ‖∫ α in (0 : ℝ)..1, F α‖ ≤ c1 χ * ‖Y‖ := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := c1 χ * ‖Y‖) (f := F) fun α _ => by
        rw [hFdef]
        exact norm_schur_df1_le χ _ Y
    simpa using hb
  have hscale : Matrix.of (fun u v => (first (χ.fδ δ) (g₁ u - g₁ v) (g₀ u - g₀ v) : ℂ) * Y u v) =
      ((δ⁻¹) ^ 2 : ℝ) •
        Matrix.of (fun u v => (first (χ.fδ 1) (h₁ u - h₁ v) (h₀ u - h₀ v) : ℂ) * Y u v) := by
    ext u v
    simp only [Matrix.of_apply, Matrix.smul_apply, first_fδ χ hδ, Complex.real_smul, h₁, h₀, sub_div]
    push_cast; ring
  rw [hscale, hS1, norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) 2)]
  calc (δ⁻¹) ^ 2 * ‖∫ α in (0 : ℝ)..1, F α‖
      ≤ (δ⁻¹) ^ 2 * (c1 χ * ‖Y‖) := by gcongr
    _ = c1 χ * (δ⁻¹) ^ 2 * ‖Y‖ := by ring

/-- **2nd divided difference (3 resolvents)**: dimension-free bound `(c₂(χ) / 2) δ⁻³ ‖Y‖`. -/
theorem schur2_bound (χ : Cutoff) {δ : ℝ} (hδ : 0 < δ) (g₂ g₁ g₀ : n → ℝ) (Y : Matrix n n ℂ) :
    ‖Matrix.of (fun u v =>
      (second (χ.fδ δ) (g₂ u - g₂ v) (g₁ u - g₁ v) (g₀ u - g₀ v) : ℂ) * Y u v)‖ ≤
      (c2 χ / 2) * (δ⁻¹) ^ 3 * ‖Y‖ := by
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℂ _
  have hs := ImbrieModel.AE.Kernel.unit_smooth χ
  have h1s : ContDiff ℝ (⊤ : ℕ∞) (deriv (χ.fδ 1)) := (contDiff_infty_iff_deriv.mp hs).2
  have h2s : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv (χ.fδ 1))) := (contDiff_infty_iff_deriv.mp h1s).2
  set h₂ : n → ℝ := fun u => g₂ u / δ
  set h₁ : n → ℝ := fun u => g₁ u / δ
  set h₀ : n → ℝ := fun u => g₀ u / δ
  set F : ℝ → ℝ → Matrix n n ℂ := fun α β =>
    α • TD.schur (fun u => h₁ u + α * (h₀ u - h₁ u) + α * β * (h₂ u - h₀ u))
      (fun x => ((deriv (deriv (χ.fδ 1)) x : ℝ) : ℂ)) Y with hFdef
  set G : n → n → ℝ → ℝ → Matrix n n ℂ := fun u v α β =>
    (((α * deriv (deriv (χ.fδ 1)) ((h₁ u - h₁ v) + α * ((h₀ u - h₀ v) - (h₁ u - h₁ v)) +
      α * β * ((h₂ u - h₂ v) - (h₀ u - h₀ v))) : ℝ) : ℂ) * Y u v) •
      Matrix.single u v (1 : ℂ) with hGdef
  have hGc2 : ∀ u v, Continuous (fun p : ℝ × ℝ => G u v p.1 p.2) := fun u v => by
    dsimp [G]
    exact ((ofRealCLM.continuous.comp (continuous_fst.mul (h2s.continuous.comp (by fun_prop)))).mul
      continuous_const).smul continuous_const
  have hFG : ∀ α β, F α β = ∑ u, ∑ v, G u v α β := by
    intro α β; ext u v
    simp only [F, G, TD.schur, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.single_apply, Complex.real_smul, smul_eq_mul, ite_and]
    rw [Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (by simp),
      Finset.sum_eq_single v (fun b _ hb => by simp [hb]) (by simp)]
    simp only [↓reduceIte, mul_one]
    have he : h₁ u + α * (h₀ u - h₁ u) + α * β * (h₂ u - h₀ u) -
        (h₁ v + α * (h₀ v - h₁ v) + α * β * (h₂ v - h₀ v)) =
        (h₁ u - h₁ v) + α * ((h₀ u - h₀ v) - (h₁ u - h₁ v)) +
          α * β * ((h₂ u - h₂ v) - (h₀ u - h₀ v)) := by ring
    rw [he]
    push_cast; ring
  have hS2 : Matrix.of (fun u v =>
      (second (χ.fδ 1) (h₂ u - h₂ v) (h₁ u - h₁ v) (h₀ u - h₀ v) : ℂ) * Y u v) =
      ∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1, F α β := by
    have hinter : ∀ α, (∫ β in (0 : ℝ)..1, F α β) =
        ∑ u, ∑ v, ∫ β in (0 : ℝ)..1, G u v α β := by
      intro α
      have hGβ : ∀ u v, Continuous (G u v α) := fun u v =>
        (hGc2 u v).comp (by fun_prop : Continuous fun β : ℝ => (α, β))
      simp_rw [hFG α]
      rw [intervalIntegral.integral_finsetSum (fun u _ =>
        Continuous.intervalIntegrable (continuous_finsetSum _ fun v _ => hGβ u v) _ _)]
      refine Finset.sum_congr rfl fun u _ => ?_
      exact intervalIntegral.integral_finsetSum fun v _ => (hGβ u v).intervalIntegrable _ _
    simp_rw [hinter]
    rw [intervalIntegral.integral_finsetSum (fun u _ =>
      Continuous.intervalIntegrable (continuous_finsetSum _ fun v _ =>
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hGc2 u v) 0 1) _ _)]
    have hrow : ∀ u, (∫ α in (0 : ℝ)..1, ∑ v, ∫ β in (0 : ℝ)..1, G u v α β) =
        ∑ v, ∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1, G u v α β := fun u =>
      intervalIntegral.integral_finsetSum fun v _ =>
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (hGc2 u v) 0 1).intervalIntegrable _ _
    simp_rw [hrow, hGdef, intervalIntegral.integral_smul_const, intervalIntegral.integral_mul_const]
    ext u v
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul, ite_and]
    rw [Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (by simp),
      Finset.sum_eq_single v (fun b _ hb => by simp [hb]) (by simp)]
    simp only [↓reduceIte, mul_one, second_integral (χ.fδ 1) hs]
    simp_rw [intervalIntegral.integral_ofReal]
  have hnorm2 : ‖∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1, F α β‖ ≤ (c2 χ / 2) * ‖Y‖ := by
    have hinner : ∀ α ∈ Set.Ioc (0 : ℝ) 1,
        ‖∫ β in (0 : ℝ)..1, F α β‖ ≤ α * (c2 χ * ‖Y‖) := by
      intro α hα
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := α * (c2 χ * ‖Y‖)) (f := F α) fun β _ => by
          rw [hFdef]
          dsimp only
          rw [norm_smul, Real.norm_of_nonneg hα.1.le]
          exact mul_le_mul_of_nonneg_left (norm_schur_ddf1_le χ _ Y) hα.1.le
      simpa using hb
    have houter := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun α => ∫ β in (0 : ℝ)..1, F α β) zero_le_one
      (Filter.Eventually.of_forall fun α hα => hinner α hα)
      ((continuous_id.mul continuous_const).intervalIntegrable 0 1)
    have hint_id : ∫ α in (0 : ℝ)..1, α * (c2 χ * ‖Y‖) = (c2 χ / 2) * ‖Y‖ := by
      rw [intervalIntegral.integral_mul_const]
      have hd : ∀ α ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t ^ 2 / 2) α α := by
        intro α _
        exact (((hasDerivAt_id α).pow 2).div_const 2).congr_deriv (by dsimp only [id]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable _ _)]
      ring
    exact houter.trans_eq hint_id
  have hscale : Matrix.of (fun u v =>
      (second (χ.fδ δ) (g₂ u - g₂ v) (g₁ u - g₁ v) (g₀ u - g₀ v) : ℂ) * Y u v) =
      ((δ⁻¹) ^ 3 : ℝ) • Matrix.of (fun u v =>
        (second (χ.fδ 1) (h₂ u - h₂ v) (h₁ u - h₁ v) (h₀ u - h₀ v) : ℂ) * Y u v) := by
    ext u v
    simp only [Matrix.of_apply, Matrix.smul_apply, second_fδ χ hδ, Complex.real_smul,
      h₂, h₁, h₀, sub_div]
    push_cast; ring
  rw [hscale, hS2, norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) 3)]
  calc (δ⁻¹) ^ 3 * ‖∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1, F α β‖
      ≤ (δ⁻¹) ^ 3 * ((c2 χ / 2) * ‖Y‖) := by gcongr
    _ = (c2 χ / 2) * (δ⁻¹) ^ 3 * ‖Y‖ := by ring

/-- Entrywise multiplication by a real difference `d u - d v` with `|d u| ≤ M` is `[diag d, Y]`
and has operator norm at most `2 M ‖Y‖`. -/
theorem diagDiff_bound (d : n → ℝ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u, |d u| ≤ M)
    (Y : Matrix n n ℂ) :
    ‖Matrix.of (fun u v => ((d u - d v : ℝ) : ℂ) * Y u v)‖ ≤ 2 * M * ‖Y‖ := by
  set D : Matrix n n ℂ := Matrix.diagonal fun u => (d u : ℂ)
  have hD : ‖D‖ ≤ M := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg hM0).mpr fun u => ?_
    simpa [Complex.norm_real, Real.norm_eq_abs] using hM u
  have heq : Matrix.of (fun u v => ((d u - d v : ℝ) : ℂ) * Y u v) = D * Y - Y * D := by
    ext u v
    simp only [D, Matrix.of_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    push_cast; ring
  rw [heq]
  have h1 := Matrix.l2_opNorm_mul D Y
  have h2 := Matrix.l2_opNorm_mul Y D
  have h3 := norm_sub_le (D * Y) (Y * D)
  have hMY : ‖D‖ * ‖Y‖ ≤ M * ‖Y‖ := mul_le_mul_of_nonneg_right hD (norm_nonneg Y)
  linarith

end MatrixBounds

end PZ
