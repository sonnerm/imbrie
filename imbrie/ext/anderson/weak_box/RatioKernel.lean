import Mathlib

/-! A weighted change of variables for one independent diagonal potential in
the one-dimensional Anderson recurrence. Nonnegative integrals allow unbounded
test functions. The two exceptional points have zero Lebesgue measure. -/

open MeasureTheory Set
open scoped ENNReal

namespace AndersonTransfer

/-- The one-dimensional version of the Lebesgue change of variables formula. -/
theorem lintegral_image_deriv {s : Set ℝ} {f f' : ℝ → ℝ}
    (hs : MeasurableSet s) (hd : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x)
    (hi : InjOn f s) (g : ℝ → ℝ≥0∞) :
    ∫⁻ v in f '' s, g v = ∫⁻ s' in s, ENNReal.ofReal |f' s'| * g (f s') := by
  simpa only [ContinuousLinearMap.det_toSpanSingleton] using
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
      (fun x hx => (hd x hx).hasFDerivWithinAt) hi g

/-- Substitute v = c - 1/s. The pole at s=0 and its missing image v=c
are null. The formula holds for arbitrary nonnegative extended-real tests. -/
theorem lintegral_sub_inv (c : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ v, g v) = ∫⁻ s : ℝ, ENNReal.ofReal |(s^2)⁻¹| * g (c - s⁻¹) := by
  let f := fun s : ℝ => c - s⁻¹
  have himg : f '' ({0}ᶜ : Set ℝ) = {c}ᶜ := by
    ext v
    constructor
    · rintro ⟨s, hs, rfl⟩
      change s ≠ 0 at hs
      change c - s⁻¹ ≠ c
      exact fun h => (inv_ne_zero hs) (by linarith)
    · intro hv
      change v ≠ c at hv
      refine ⟨(c-v)⁻¹, ?_, ?_⟩
      · exact inv_ne_zero (sub_ne_zero.mpr hv.symm)
      · dsimp [f]
        rw [inv_inv]
        ring
  have hd : ∀ s ∈ ({0}ᶜ : Set ℝ), HasDerivWithinAt f ((s^2)⁻¹) {0}ᶜ s := by
    intro s hs
    change s ≠ 0 at hs
    simpa [f] using ((hasDerivAt_inv hs).const_sub c).hasDerivWithinAt (s := {0}ᶜ)
  have hi : InjOn f ({0}ᶜ : Set ℝ) := by
    intro s _ t _ h
    exact inv_injective (sub_right_inj.mp h)
  have h := lintegral_image_deriv (measurableSet_singleton (0:ℝ)).compl hd hi g
  simpa only [himg, restrict_compl_singleton, f] using h

/-- Section 3 of the derivation, for one weighted transition: the Jacobian
and the weight |s| leave one inverse absolute value in the output density. -/
theorem weighted_ratio_step (c : ℝ) (ρ g : ℝ → ℝ≥0∞) :
    (∫⁻ v : ℝ, ρ v * ENNReal.ofReal |(c-v)⁻¹| * g ((c-v)⁻¹)) =
      ∫⁻ s : ℝ, ENNReal.ofReal |s⁻¹| * ρ (c-s⁻¹) * g s := by
  rw [lintegral_sub_inv c (fun v => ρ v * ENNReal.ofReal |(c-v)⁻¹| * g ((c-v)⁻¹))]
  apply lintegral_congr
  intro s
  simp only [sub_sub_cancel, inv_inv]
  have h : |(s^2)⁻¹| * |s| = |s⁻¹| := by
    rw [← abs_mul]
    congr 1
    by_cases hs : s = 0
    · simp [hs]
    · field_simp
  rw [← h, ENNReal.ofReal_mul (abs_nonneg _)]
  ac_rfl

/-- Given the incoming ratio u, average the weighted test at the next site. -/
noncomputable def ratioTest (E : ℝ) (ρ g : ℝ → ℝ≥0∞) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ v : ℝ, ρ v * ENNReal.ofReal |(E-u-v)⁻¹| * g ((E-u-v)⁻¹)

/-- The density after one weighted transition from an incoming density h. -/
noncomputable def ratioDensity (E : ℝ) (ρ h : ℝ → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |s⁻¹| * ∫⁻ u : ℝ, h u * ρ (E-u-s⁻¹)

theorem ratioTest_measurable (E : ℝ) {ρ g : ℝ → ℝ≥0∞}
    (hρ : Measurable ρ) (hg : Measurable g) : Measurable (ratioTest E ρ g) := by
  unfold ratioTest
  apply Measurable.lintegral_prod_right
  unfold Function.uncurry
  fun_prop

theorem ratioDensity_measurable (E : ℝ) {ρ h : ℝ → ℝ≥0∞}
    (hρ : Measurable ρ) (hh : Measurable h) : Measurable (ratioDensity E ρ h) := by
  unfold ratioDensity
  apply Measurable.mul
  · fun_prop
  · apply Measurable.lintegral_prod_right
    unfold Function.uncurry
    fun_prop

/-- Tonelli's theorem moves one independent site from the test to the density. -/
theorem weighted_ratio_mixture (E : ℝ) {ρ h g : ℝ → ℝ≥0∞}
    (hρ : Measurable ρ) (hh : Measurable h) (hg : Measurable g) :
    (∫⁻ u, h u * ratioTest E ρ g u) = ∫⁻ s, ratioDensity E ρ h s * g s := by
  let F := fun u s : ℝ => h u * (ENNReal.ofReal |s⁻¹| * ρ (E-u-s⁻¹) * g s)
  have hF : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F
    fun_prop
  calc
    _ = ∫⁻ u, ∫⁻ s, F u s := by
      apply lintegral_congr
      intro u
      unfold ratioTest F
      rw [weighted_ratio_step (E-u), lintegral_const_mul]
      fun_prop
    _ = ∫⁻ s, ∫⁻ u, F u s := lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro s
      calc
        _ = ∫⁻ u : ℝ, (ENNReal.ofReal |s⁻¹| * g s) * (h u * ρ (E-u-s⁻¹)) := by
          apply lintegral_congr
          intro u
          unfold F
          ac_rfl
        _ = _ := by
          unfold ratioDensity
          rw [lintegral_const_mul]
          · ac_rfl
          · fun_prop

/-- Move a finite segment of independent sites from the test to the density. -/
theorem weighted_ratio_iterate (E : ℝ) {ρ h g : ℝ → ℝ≥0∞}
    (hρ : Measurable ρ) (hh : Measurable h) (hg : Measurable g) (n : ℕ) :
    (∫⁻ u, h u * (ratioTest E ρ)^[n] g u) =
      ∫⁻ s, (ratioDensity E ρ)^[n] h s * g s := by
  have htest (j : ℕ) : Measurable ((ratioTest E ρ)^[j] g) := by
    induction j with
    | zero => exact hg
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ratioTest_measurable E hρ ih
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply' (ratioTest E ρ),
      Function.iterate_succ_apply (ratioDensity E ρ)]
    rw [weighted_ratio_mixture E hρ hh (htest n)]
    exact ih (ratioDensity_measurable E hρ hh)

end AndersonTransfer
