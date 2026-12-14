import Mathlib

/-!
# A fractional-moment integral bound

For a probability density `ρ ≤ M` on `ℝ`, the weighted integral of `|c v + d|^{-1/2}` is at most
`4 √M / √|c|`, uniformly in `d`. This is the a-priori bound behind fractional-moment estimates.
-/

open scoped ENNReal NNReal
open MeasureTheory

namespace Anderson

/-- `∫_{|t| < δ} |t|^{-1/2} dt ≤ 4 √δ`. -/
theorem lintegral_indicator_inv_sqrt_le (δ : ℝ) (hδ : 0 < δ) :
    ∫⁻ t, Set.indicator {t : ℝ | |t| < δ}
        (fun t => (ENNReal.ofReal (Real.sqrt |t|))⁻¹) t ≤ ENNReal.ofReal (4 * Real.sqrt δ) := by
  set h : ℝ → ℝ≥0∞ :=
    (Set.Ioc 0 δ).indicator (fun t => ENNReal.ofReal (t ^ (-(1 / 2) : ℝ))) with hh
  have hmeas : Measurable h :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator measurableSet_Ioc
  have hr : (-1 : ℝ) < -(1 / 2) := by norm_num
  have hint_h : ∫⁻ t, h t = ENNReal.ofReal (2 * Real.sqrt δ) := by
    rw [hh, lintegral_indicator measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).1
          (intervalIntegral.intervalIntegrable_rpow' hr))
        ((ae_restrict_iff' measurableSet_Ioc).2
          (Filter.Eventually.of_forall fun t ht => Real.rpow_nonneg ht.1.le _)),
      ← intervalIntegral.integral_of_le hδ.le, integral_rpow (Or.inl hr)]
    congr 1
    have h2 : (-(1 / 2) + 1 : ℝ) = 1 / 2 := by norm_num
    rw [h2, Real.zero_rpow (by norm_num), ← Real.sqrt_eq_rpow]
    ring
  have key : ∀ u : ℝ, 0 < u → u < δ → (ENNReal.ofReal (Real.sqrt u))⁻¹ ≤ h u := by
    intro u hu huδ
    have hmem : u ∈ Set.Ioc 0 δ := ⟨hu, huδ.le⟩
    rw [hh, Set.indicator_of_mem hmem, ← ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.2 hu),
      Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
  calc ∫⁻ t, Set.indicator {t : ℝ | |t| < δ}
        (fun t => (ENNReal.ofReal (Real.sqrt |t|))⁻¹) t
      ≤ ∫⁻ t, (h t + h (-t)) := by
        have h0 : ({0}ᶜ : Set ℝ) ∈ ae (volume : Measure ℝ) :=
          compl_mem_ae_iff.2 (measure_singleton 0)
        refine lintegral_mono_ae ?_
        filter_upwards [h0] with t ht
        have ht0 : t ≠ 0 := ht
        by_cases htδ : |t| < δ
        · rw [Set.indicator_of_mem (by exact htδ)]
          rcases lt_or_gt_of_ne ht0 with hneg | hpos
          · have habs : |t| = -t := abs_of_neg hneg
            rw [habs] at htδ ⊢
            exact (key (-t) (by linarith) htδ).trans le_add_self
          · have habs : |t| = t := abs_of_pos hpos
            rw [habs] at htδ ⊢
            exact (key t hpos htδ).trans le_self_add
        · rw [Set.indicator_of_notMem (by exact htδ)]
          exact zero_le
    _ = ENNReal.ofReal (4 * Real.sqrt δ) := by
        rw [lintegral_add_left hmeas, lintegral_neg_eq_self h, hint_h,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- The translation-invariant core: a density `ρ ≤ M` integrates `|v - a|^{-1/2}` to at most
`4 √M`. -/
theorem lintegral_mul_inv_sqrt_sub_le (ρ : ℝ → ℝ≥0) (hρ : Measurable ρ) (M : ℝ) (hM : 0 < M)
    (hb : ∀ v, (ρ v : ℝ) ≤ M) (hint : ∫⁻ v, (ρ v : ℝ≥0∞) = 1) (a : ℝ) :
    ∫⁻ v, (ρ v : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt |v - a|))⁻¹ ≤
      ENNReal.ofReal (4 * Real.sqrt M) := by
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  set s : ℝ := (2 * Real.sqrt M)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  set δ : ℝ := s ^ 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hsqrtδ : Real.sqrt δ = s := Real.sqrt_sq hs0.le
  set F : ℝ → ℝ≥0∞ := Set.indicator {t : ℝ | |t| < δ}
    (fun t => (ENNReal.ofReal (Real.sqrt |t|))⁻¹) with hF
  have hρM : ∀ v, (ρ v : ℝ≥0∞) ≤ ENNReal.ofReal M := fun v => by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hb v)
  have hpt : ∀ v, (ρ v : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt |v - a|))⁻¹ ≤
      (ρ v : ℝ≥0∞) * ENNReal.ofReal (2 * Real.sqrt M) + ENNReal.ofReal M * F (v - a) := by
    intro v
    by_cases hv : |v - a| < δ
    · have hFv : F (v - a) = (ENNReal.ofReal (Real.sqrt |v - a|))⁻¹ := by
        rw [hF, Set.indicator_of_mem (by exact hv)]
      rw [hFv]
      exact (mul_le_mul_left (hρM v) _).trans le_add_self
    · rw [not_lt] at hv
      have h1 : (ENNReal.ofReal (Real.sqrt |v - a|))⁻¹ ≤ ENNReal.ofReal (2 * Real.sqrt M) := by
        have h2 : ENNReal.ofReal (2 * Real.sqrt M) = (ENNReal.ofReal s)⁻¹ := by
          rw [← ENNReal.ofReal_inv_of_pos hs0, hs, inv_inv]
        rw [h2]
        refine ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal ?_)
        rw [← hsqrtδ]
        exact Real.sqrt_le_sqrt hv
      exact (mul_le_mul_right h1 _).trans le_self_add
  calc ∫⁻ v, (ρ v : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt |v - a|))⁻¹
      ≤ ∫⁻ v, ((ρ v : ℝ≥0∞) * ENNReal.ofReal (2 * Real.sqrt M) +
          ENNReal.ofReal M * F (v - a)) := lintegral_mono hpt
    _ = ENNReal.ofReal (2 * Real.sqrt M) + ENNReal.ofReal M * ∫⁻ t, F t := by
        rw [lintegral_add_left (hρ.coe_nnreal_ennreal.mul_const _),
          lintegral_mul_const _ hρ.coe_nnreal_ennreal, hint, one_mul,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_sub_right_eq_self F a]
    _ ≤ ENNReal.ofReal (2 * Real.sqrt M) + ENNReal.ofReal M * ENNReal.ofReal (4 * Real.sqrt δ) := by
        gcongr
        exact lintegral_indicator_inv_sqrt_le δ hδ0
    _ = ENNReal.ofReal (4 * Real.sqrt M) := by
        rw [← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
          hsqrtδ, hs]
        congr 1
        have hMM : M = Real.sqrt M * Real.sqrt M := (Real.mul_self_sqrt hM.le).symm
        have hne : Real.sqrt M ≠ 0 := hsM.ne'
        calc 2 * Real.sqrt M + M * (4 * (2 * Real.sqrt M)⁻¹)
            = 2 * Real.sqrt M + Real.sqrt M * Real.sqrt M * (4 * (2 * Real.sqrt M)⁻¹) := by
              rw [← hMM]
          _ = 4 * Real.sqrt M := by
              field_simp
              ring

theorem lintegral_inv_sqrt_le (ρ : ℝ → ℝ≥0) (hρ : Measurable ρ) (M : ℝ) (hM : 0 < M)
    (hb : ∀ v, (ρ v : ℝ) ≤ M) (hint : ∫⁻ v, (ρ v : ℝ≥0∞) = 1) (c d : ℝ) (A : ℝ≥0∞) :
    ∫⁻ v, (ρ v : ℝ≥0∞) * (A / ENNReal.ofReal (Real.sqrt |c * v + d|)) ≤
      ENNReal.ofReal (4 * Real.sqrt M) * (A / ENNReal.ofReal (Real.sqrt |c|)) := by
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  by_cases hc : c = 0
  · by_cases hA : A = 0
    · simp [hA]
    · have h4 : ENNReal.ofReal (4 * Real.sqrt M) ≠ 0 := by
        rw [Ne, ENNReal.ofReal_eq_zero, not_le]
        positivity
      have hdiv : A / ENNReal.ofReal (Real.sqrt |c|) = ⊤ := by
        rw [hc, abs_zero, Real.sqrt_zero, ENNReal.ofReal_zero]
        exact ENNReal.div_zero hA
      rw [hdiv, ENNReal.mul_top h4]
      exact le_top
  · set a : ℝ := -d / c with ha
    have hsc : 0 < Real.sqrt |c| := Real.sqrt_pos.2 (abs_pos.2 hc)
    have hc0 : ENNReal.ofReal (Real.sqrt |c|) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      exact hsc
    have hfun : ∀ v, (ρ v : ℝ≥0∞) * (A / ENNReal.ofReal (Real.sqrt |c * v + d|)) =
        (A / ENNReal.ofReal (Real.sqrt |c|)) *
          ((ρ v : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt |v - a|))⁻¹) := by
      intro v
      have h1 : c * v + d = c * (v - a) := by
        rw [ha]
        field_simp
        ring
      rw [h1, abs_mul, Real.sqrt_mul (abs_nonneg c), ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top)]
      ring
    have hmeas : Measurable fun v : ℝ =>
        (ρ v : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt |v - a|))⁻¹ := by
      fun_prop
    simp_rw [hfun]
    rw [lintegral_const_mul _ hmeas, mul_comm]
    gcongr
    exact lintegral_mul_inv_sqrt_sub_le ρ hρ M hM hb hint a

end Anderson