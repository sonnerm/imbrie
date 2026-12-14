import imbrie.ext.anderson.Dynamical
import imbrie.ext.anderson.RightSolution
import imbrie.ext.anderson.SpectralAveraging
import imbrie.ext.anderson.FractionalIntegral
import imbrie.ext.anderson.Resample

/-!
# Unconditional localization of the Anderson chain at large disorder

If the single-site law has a density bounded by `M < 1/16` with bounded
support, then the unit-hopping Anderson spin chain is LIOM localized, and
almost every sample is sample localized. No one-particle input is assumed.

Proof of the one-particle estimate (mean overlap of the orbitals at `x ≤ y`):

* the overlap of the `k`-th orbital is at most its weight at `x` times
  `√|θ_y| / √|θ_x|`, where `θ` is the right Dirichlet solution at the `k`-th
  eigenvalue (`weight_mul_weight_le`); this ratio does not involve the
  potential at `x`;
* averaging over the potential at `x` turns the sum over orbitals into an
  integral over the energy (`spectral_averaging`);
* at fixed energy, averaging over the potential at `x+1, …, y` one site at a
  time gives a factor `4 √M` per site (`lintegral_inv_sqrt_le`).
-/

open MeasureTheory MBL
open scoped ENNReal NNReal

noncomputable section
namespace Anderson

/-- A single-site law with a bounded density of bounded support. -/
structure SmallDensity (ν : Measure ℝ) (ρ : ℝ → ℝ≥0) (M R : ℝ) : Prop where
  meas : Measurable ρ
  law : ν = volume.withDensity fun v => (ρ v : ℝ≥0∞)
  bound : ∀ v, (ρ v : ℝ) ≤ M
  support : ∀ v, R < |v| → ρ v = 0

namespace SmallDensity

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {ρ : ℝ → ℝ≥0} {M R : ℝ}

omit [IsProbabilityMeasure ν] in
theorem lintegral_eq (h : SmallDensity ν ρ M R) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ v, f v ∂ν = ∫⁻ v, (ρ v : ℝ≥0∞) * f v := by
  have hm : Measurable fun v => (ρ v : ℝ≥0∞) := h.meas.coe_nnreal_ennreal
  conv_lhs => rw [h.law]
  exact lintegral_withDensity_eq_lintegral_mul volume hm hf

theorem lintegral_density (h : SmallDensity ν ρ M R) : ∫⁻ v, (ρ v : ℝ≥0∞) = 1 := by
  have h1 := h.lintegral_eq (fun _ => 1) measurable_const
  simpa using h1.symm

theorem M_pos (h : SmallDensity ν ρ M R) : 0 < M := by
  by_contra hM
  rw [not_lt] at hM
  have hz : ∀ v, (ρ v : ℝ≥0∞) = 0 := by
    intro v
    have h1 : (ρ v : ℝ) ≤ 0 := (h.bound v).trans hM
    have h2 : ρ v = 0 := le_antisymm (by exact_mod_cast h1) bot_le
    simp [h2]
  have h1 := h.lintegral_density
  simp [hz] at h1

omit [IsProbabilityMeasure ν] in
theorem coe_le (h : SmallDensity ν ρ M R) (v : ℝ) : (ρ v : ℝ≥0∞) ≤ ENNReal.ofReal M := by
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (h.bound v)

omit [IsProbabilityMeasure ν] in
theorem ae_bounded_site (h : SmallDensity ν ρ M R) :
    ∀ᵐ v ∂ν, |v| ≤ R := by
  have hs : MeasurableSet {v : ℝ | |v| ≤ R} := measurableSet_le measurable_norm measurable_const
  rw [ae_iff]
  have hc : MeasurableSet ({v : ℝ | |v| ≤ R}ᶜ) := hs.compl
  have h1 := h.lintegral_eq (({v : ℝ | |v| ≤ R}ᶜ).indicator fun _ => 1)
    (measurable_const.indicator hc)
  rw [lintegral_indicator hc] at h1
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    one_mul] at h1
  change ν ({v : ℝ | |v| ≤ R}ᶜ) = 0
  rw [h1]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards with v
  by_cases hv : v ∈ ({v : ℝ | |v| ≤ R}ᶜ)
  · have hR : R < |v| := by
      by_contra hle
      exact hv (not_lt.mp hle)
    simp [h.support v hR]
  · simp [hv]

theorem ae_bounded (h : SmallDensity ν ρ M R) :
    ∀ᵐ ω ∂(disorderLaw ν), ∀ n : ℕ, |ω n| ≤ R := by
  rw [ae_all_iff]
  intro n
  exact (measurePreserving_eval_infinitePi (fun _ => ν) n).quasiMeasurePreserving.ae h.ae_bounded_site

/-- The rate per site. -/
def rate (M : ℝ) : ℝ≥0∞ := ENNReal.ofReal (4 * Real.sqrt M)

theorem measurable_thetaRatio_left (L a b : ℕ) (e : Disorder → ℝ) (he : Measurable e) :
    Measurable fun ω : Disorder => thetaRatio L ω (e ω) a b := by
  change Measurable ((fun p : Disorder × ℝ => thetaRatio L p.1 p.2 a b) ∘
    (fun ω : Disorder => (ω, e ω)))
  exact Measurable.comp (measurable_thetaRatio L a b) (measurable_id.prodMk he)

theorem measurable_thetaRatio_right (L a b : ℕ) (ω : Disorder) :
    Measurable fun E : ℝ => thetaRatio L ω E a b := by
  change Measurable ((fun p : Disorder × ℝ => thetaRatio L p.1 p.2 a b) ∘
    (fun E : ℝ => (ω, E)))
  exact Measurable.comp (measurable_thetaRatio L a b) (measurable_const.prodMk measurable_id)

/-- Fractional moment of the right solution: a factor `4 √M` per site. -/
theorem lintegral_thetaRatio_le_sites (νs : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (νs i)]
    {dens : ℕ → ℝ → ℝ≥0} (sites : ∀ i, SmallDensity (νs i) (dens i) M R) (L : ℕ) (E : ℝ) (b : ℕ) (hb : b < L) :
    ∀ (d a : ℕ), a + d = b →
      ∫⁻ ω, thetaRatio L ω E a b ∂(Measure.infinitePi νs) ≤ rate M ^ d := by
  intro d
  induction d with
  | zero =>
    intro a hab
    have hab' : a = b := by omega
    subst hab'
    calc
      ∫⁻ ω, thetaRatio L ω E a a ∂(Measure.infinitePi νs) ≤ ∫⁻ _ω, 1 ∂(Measure.infinitePi νs) :=
        lintegral_mono fun ω => ENNReal.div_self_le_one
      _ = rate M ^ 0 := by simp
  | succ d ih =>
    intro a hab
    have hmeas : Measurable fun ω : Disorder => thetaRatio L ω E a b :=
      measurable_thetaRatio_left L a b (fun _ => E) measurable_const
    rw [lintegral_resample_infinitePi νs (a + 1) _ hmeas]
    have hinner : ∀ ω : Disorder,
        ∫⁻ v, thetaRatio L (Function.update ω (a + 1) v) E a b ∂(νs (a+1)) ≤
          rate M * thetaRatio L ω E (a + 1) b := by
      intro ω
      let h := sites (a+1)
      have hstep : ∀ v : ℝ, thetaRatio L (Function.update ω (a + 1) v) E a b =
          ENNReal.ofReal (Real.sqrt |theta L ω E b|) /
            ENNReal.ofReal (Real.sqrt |(-theta L ω E (a + 1)) * v +
              (E * theta L ω E (a + 1) - theta L ω E (a + 2))|) := by
        intro v
        unfold thetaRatio
        rw [theta_update ω E (by omega : a + 1 ≤ b) v,
          theta_step (Function.update ω (a + 1) v) E (by omega : a + 1 < L),
          theta_update ω E (le_refl (a + 1)) v,
          theta_update ω E (by omega : a + 1 ≤ a + 2) v, Function.update_self]
        have e : (E - v) * theta L ω E (a + 1) - theta L ω E (a + 2) =
            (-theta L ω E (a + 1)) * v + (E * theta L ω E (a + 1) - theta L ω E (a + 2)) := by
          ring
        rw [e]
      simp only [hstep]
      rw [h.lintegral_eq _ (by fun_prop)]
      have hk := lintegral_inv_sqrt_le (dens (a+1)) h.meas M h.M_pos h.bound h.lintegral_density
        (-theta L ω E (a + 1)) (E * theta L ω E (a + 1) - theta L ω E (a + 2))
        (ENNReal.ofReal (Real.sqrt |theta L ω E b|))
      rw [abs_neg] at hk
      exact hk
    calc
      ∫⁻ ω, ∫⁻ v, thetaRatio L (Function.update ω (a + 1) v) E a b ∂(νs (a+1)) ∂(Measure.infinitePi νs)
          ≤ ∫⁻ ω, rate M * thetaRatio L ω E (a + 1) b ∂(Measure.infinitePi νs) :=
        lintegral_mono hinner
      _ = rate M * ∫⁻ ω, thetaRatio L ω E (a + 1) b ∂(Measure.infinitePi νs) := by
        rw [lintegral_const_mul]
        exact measurable_thetaRatio_left L (a + 1) b (fun _ => E) measurable_const
      _ ≤ rate M * rate M ^ d := by
        gcongr
        exact ih (a + 1) (by omega)
      _ = rate M ^ (d + 1) := by rw [pow_succ, mul_comm]

theorem lintegral_thetaRatio_le (h : SmallDensity ν ρ M R) (L : ℕ) (E : ℝ) (b : ℕ) (hb : b < L) :
    ∀ (d a : ℕ), a + d = b →
      ∫⁻ ω, thetaRatio L ω E a b ∂(disorderLaw ν) ≤ rate M ^ d :=
  lintegral_thetaRatio_le_sites (fun _ => ν) (fun _ => h) L E b hb

/-- The restriction of a sequence of potentials to the chain of length `L`. -/
def restr (L : ℕ) (ω : Disorder) : Fin L → ℝ := fun i => ω i.val

theorem measurable_restr (L : ℕ) : Measurable (restr L) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply j.val

theorem restr_update (L : ℕ) (ω : Disorder) (x : Fin L) (v : ℝ) :
    restr L (Function.update ω x.val v) = Function.update (restr L ω) x v := by
  funext j
  by_cases hj : j = x
  · subst hj
    simp [restr]
  · have hne : j.val ≠ x.val := fun e => hj (Fin.ext e)
    simp [restr, hj, hne]

/-- The mean overlap of the orbitals at `x ≤ y`, in `[0, ∞]`. -/
theorem lintegral_overlap_le_sites (νs : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (νs i)]
    {dens : ℕ → ℝ → ℝ≥0} (sites : ∀ i, SmallDensity (νs i) (dens i) M R) (L : ℕ) (x y : Fin L) (hxy : x ≤ y) :
    ∫⁻ ω, ENNReal.ofReal ((weightsOfBasis (eigenbasis (restr L ω))).overlap x y)
        ∂(Measure.infinitePi νs) ≤
      ENNReal.ofReal M * (ENNReal.ofReal (2 * (R + 2)) * rate M ^ (y.val - x.val)) := by
  have hxy' : x.val ≤ y.val := hxy
  -- the pointwise majorant
  let F : Disorder → ℝ≥0∞ := fun ω => ∑ k : Fin L,
    ENNReal.ofReal ((weightsOfBasis (eigenbasis (restr L ω))).weight k x) *
      thetaRatio L ω ((oneParticle_isHermitian (restr L ω)).eigenvalues k) x.val y.val
  have hF : Measurable F := by
    refine Finset.measurable_sum _ fun k _ => ?_
    refine Measurable.mul ?_ ?_
    · exact ENNReal.measurable_ofReal.comp
        ((measurable_eigenbasis_weight k x).comp (measurable_restr L))
    · exact measurable_thetaRatio_left L x.val y.val _
        ((measurable_eigenvalue k).comp (measurable_restr L))
  have hpt : ∀ ω : Disorder,
      ENNReal.ofReal ((weightsOfBasis (eigenbasis (restr L ω))).overlap x y) ≤ F ω := by
    intro ω
    unfold OrbitalMass.overlap
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg
      ((weightsOfBasis (eigenbasis (restr L ω))).nonneg k x)
      ((weightsOfBasis (eigenbasis (restr L ω))).nonneg k y)]
    exact Finset.sum_le_sum fun k _ => weight_mul_weight_le ω k x y hxy
  -- energy integral at fixed disorder
  let J : Disorder → ℝ≥0∞ := fun ω =>
    ∫⁻ E in Set.Icc (-(R + 2)) (R + 2), thetaRatio L ω E x.val y.val
  have hJ : Measurable J :=
    Measurable.lintegral_prod_right' (measurable_thetaRatio L x.val y.val)
  have hinner : ∀ᵐ ω ∂(Measure.infinitePi νs),
      ∫⁻ v, F (Function.update ω x.val v) ∂(νs x.val) ≤ ENNReal.ofReal M * J ω := by
    let h := sites x.val
    have support : ∀ᵐ ω ∂Measure.infinitePi νs, ∀ i : ℕ, |ω i| ≤ R := by
      rw [ae_all_iff]
      exact fun i => (measurePreserving_eval_infinitePi νs i).quasiMeasurePreserving.ae (sites i).ae_bounded_site
    filter_upwards [support] with ω hω
    have hFu : ∀ v : ℝ, F (Function.update ω x.val v) = ∑ k : Fin L,
        ENNReal.ofReal ((weightsOfBasis (eigenbasis
          (Function.update (restr L ω) x v))).weight k x) *
        (fun E => thetaRatio L ω E x.val y.val)
          ((oneParticle_isHermitian (Function.update (restr L ω) x v)).eigenvalues k) := by
      intro v
      dsimp only [F]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [restr_update]
      congr 1
      unfold thetaRatio
      rw [theta_update ω _ (le_refl x.val) v, theta_update ω _ hxy' v]
    have hmv : Measurable fun v : ℝ => F (Function.update ω x.val v) :=
      hF.comp (measurable_update ω)
    rw [h.lintegral_eq _ hmv]
    simp only [hFu]
    exact spectral_averaging (restr L ω) x R (ENNReal.ofReal M)
      (fun v => (dens x.val v : ℝ≥0∞)) (fun E => thetaRatio L ω E x.val y.val)
      h.meas.coe_nnreal_ennreal
      (measurable_thetaRatio_right L x.val y.val ω)
      h.coe_le (fun v hv => by simp [h.support v hv]) (fun j _ => hω j.val)
  have hswap : ∫⁻ ω, J ω ∂(Measure.infinitePi νs) =
      ∫⁻ E in Set.Icc (-(R + 2)) (R + 2), ∫⁻ ω, thetaRatio L ω E x.val y.val ∂(Measure.infinitePi νs) :=
    lintegral_lintegral_swap (measurable_thetaRatio L x.val y.val).aemeasurable
  calc
    ∫⁻ ω, ENNReal.ofReal ((weightsOfBasis (eigenbasis (restr L ω))).overlap x y)
        ∂(Measure.infinitePi νs) ≤ ∫⁻ ω, F ω ∂(Measure.infinitePi νs) := lintegral_mono hpt
    _ = ∫⁻ ω, ∫⁻ v, F (Function.update ω x.val v) ∂(νs x.val) ∂(Measure.infinitePi νs) :=
      lintegral_resample_infinitePi νs x.val F hF
    _ ≤ ∫⁻ ω, ENNReal.ofReal M * J ω ∂(Measure.infinitePi νs) := lintegral_mono_ae hinner
    _ = ENNReal.ofReal M * ∫⁻ ω, J ω ∂(Measure.infinitePi νs) := lintegral_const_mul _ hJ
    _ = ENNReal.ofReal M * ∫⁻ E in Set.Icc (-(R + 2)) (R + 2),
          ∫⁻ ω, thetaRatio L ω E x.val y.val ∂(Measure.infinitePi νs) := by rw [hswap]
    _ ≤ ENNReal.ofReal M * ∫⁻ _E in Set.Icc (-(R + 2)) (R + 2), rate M ^ (y.val - x.val) := by
      gcongr with E
      exact lintegral_thetaRatio_le_sites νs sites L E y.val y.isLt (y.val - x.val) x.val (by omega)
    _ = ENNReal.ofReal M * (ENNReal.ofReal (2 * (R + 2)) * rate M ^ (y.val - x.val)) := by
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        Real.volume_Icc, mul_comm (rate M ^ (y.val - x.val))]
      have hv : R + 2 - -(R + 2) = 2 * (R + 2) := by ring
      rw [hv]

theorem lintegral_overlap_le (h : SmallDensity ν ρ M R) (L : ℕ) (x y : Fin L) (hxy : x ≤ y) :
    ∫⁻ ω, ENNReal.ofReal ((weightsOfBasis (eigenbasis (restr L ω))).overlap x y)
        ∂(disorderLaw ν) ≤
      ENNReal.ofReal M * (ENNReal.ofReal (2 * (R + 2)) * rate M ^ (y.val - x.val)) :=
  lintegral_overlap_le_sites (fun _ => ν) (fun _ => h) L x y hxy

theorem integrable_overlap_measure (μ : Measure Disorder) [IsFiniteMeasure μ] (L : ℕ) (x y : Fin L) :
    Integrable (fun ω : Disorder => (weightsOfBasis (eigenbasis (restr L ω))).overlap x y)
      μ := by
  apply integrable_finsetSum
  intro k _
  have hk (z : Fin L) : Measurable
      (fun ω : Disorder => (weightsOfBasis (eigenbasis (restr L ω))).weight k z) :=
    (measurable_eigenbasis_weight k z).comp (measurable_restr L)
  apply (integrable_const (1 : ℝ)).mono' ((hk x).mul (hk y)).aestronglyMeasurable
  filter_upwards with ω
  have h1 := (weightsOfBasis (eigenbasis (restr L ω))).nonneg k x
  have h2 := (weightsOfBasis (eigenbasis (restr L ω))).nonneg k y
  have h3 := (weightsOfBasis (eigenbasis (restr L ω))).weight_le_one k x
  have h4 := (weightsOfBasis (eigenbasis (restr L ω))).weight_le_one k y
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_of_nonneg (mul_nonneg h1 h2)]
  nlinarith

theorem integrable_overlap (L : ℕ) (x y : Fin L) :
    Integrable (fun ω : Disorder => (weightsOfBasis (eigenbasis (restr L ω))).overlap x y)
      (disorderLaw ν) :=
  integrable_overlap_measure (disorderLaw ν) L x y

/-- **Exponential decay of the mean orbital overlap at large disorder.** -/
theorem overlap_decay_sites (νs : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (νs i)]
    {dens : ℕ → ℝ → ℝ≥0} (sites : ∀ i, SmallDensity (νs i) (dens i) M R) (hR : 0 ≤ R) (L : ℕ) (x y : Fin L) :
    (∫ ω, (weightsOfBasis (eigenbasis (fun i : Fin L => ω i.val))).overlap x y
      ∂(Measure.infinitePi νs)) ≤ M * (2 * (R + 2)) * (4 * Real.sqrt M) ^ Nat.dist x.val y.val := by
  have hM := (sites 0).M_pos
  have key : ∀ x y : Fin L, x ≤ y →
      (∫ ω, (weightsOfBasis (eigenbasis (restr L ω))).overlap x y ∂(Measure.infinitePi νs)) ≤
        M * (2 * (R + 2)) * (4 * Real.sqrt M) ^ (y.val - x.val) := by
    intro x y hxy
    have hnn : ∀ ω : Disorder, 0 ≤ (weightsOfBasis (eigenbasis (restr L ω))).overlap x y :=
      fun ω => (weightsOfBasis (eigenbasis (restr L ω))).overlap_nonneg x y
    have hrhs : 0 ≤ M * (2 * (R + 2)) * (4 * Real.sqrt M) ^ (y.val - x.val) := by positivity
    have hl := lintegral_overlap_le_sites νs sites L x y hxy
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_overlap_measure (Measure.infinitePi νs) L x y)
      (Filter.Eventually.of_forall hnn)] at hl
    have he : ENNReal.ofReal M * (ENNReal.ofReal (2 * (R + 2)) * rate M ^ (y.val - x.val)) =
        ENNReal.ofReal (M * (2 * (R + 2)) * (4 * Real.sqrt M) ^ (y.val - x.val)) := by
      unfold rate
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hM.le]
      congr 1
      ring
    rw [he] at hl
    exact (ENNReal.ofReal_le_ofReal_iff hrhs).mp hl
  change (∫ ω, (weightsOfBasis (eigenbasis (restr L ω))).overlap x y ∂(Measure.infinitePi νs)) ≤ _
  rcases le_total x y with hxy | hyx
  · have hd : Nat.dist x.val y.val = y.val - x.val := Nat.dist_eq_sub_of_le hxy
    rw [hd]
    exact key x y hxy
  · have hd : Nat.dist x.val y.val = x.val - y.val := Nat.dist_eq_sub_of_le_right hyx
    have hsym : ∀ ω : Disorder, (weightsOfBasis (eigenbasis (restr L ω))).overlap x y =
        (weightsOfBasis (eigenbasis (restr L ω))).overlap y x := by
      intro ω
      unfold OrbitalMass.overlap
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hd]
    simp only [hsym]
    exact key y x hyx

theorem overlap_decay (h : SmallDensity ν ρ M R) (hR : 0 ≤ R) (L : ℕ) (x y : Fin L) :
    (∫ ω, (weightsOfBasis (eigenbasis (fun i : Fin L => ω i.val))).overlap x y
      ∂(disorderLaw ν)) ≤ M * (2 * (R + 2)) * (4 * Real.sqrt M) ^ Nat.dist x.val y.val :=
  overlap_decay_sites (fun _ => ν) (fun _ => h) hR L x y

end SmallDensity

/-- **Anderson localization at large disorder, unconditionally.** If the
single-site law has a density bounded by `M < 1/16` with bounded support, the
ensemble of unit-hopping Anderson spin chains is LIOM localized. -/
theorem anderson_localized_of_small_density (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (ρ : ℝ → ℝ≥0) (M R : ℝ) (h : SmallDensity ν ρ M R) (hM : M < 1 / 16) :
    IsLIOMLocalized (disorderLaw ν) spinFamily := by
  have hM0 := h.M_pos
  have h' : SmallDensity ν ρ M (max R 0) :=
    { meas := h.meas, law := h.law, bound := h.bound,
      support := fun v hv => h.support v ((le_max_left R 0).trans_lt hv) }
  have hq : 4 * Real.sqrt M < 1 := by
    have h1 : Real.sqrt M < 1 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
      linarith
    linarith
  exact anderson_localized_of_overlap_decay ν
    (A := M * (2 * (max R 0 + 2))) (q := 4 * Real.sqrt M)
    (by have := le_max_right R 0; positivity) (by positivity) hq
    (fun L x y => h'.overlap_decay (le_max_right R 0) L x y)
    (fun L ω i a r => tail_le_crossSum (fun j : Fin L => ω j.val) i a r)

/-- Almost every sample of the Anderson chain at large disorder is sample localized. -/
theorem anderson_sample_of_small_density (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (ρ : ℝ → ℝ≥0) (M R : ℝ) (h : SmallDensity ν ρ M R) (hM : M < 1 / 16) :
    ∀ᵐ ω ∂(disorderLaw ν), IsLIOMLocalizedSample fun L => spinFamily L ω :=
  isLIOMLocalizedSample_ae (anderson_localized_of_small_density ν ρ M R h hM)

end Anderson

end