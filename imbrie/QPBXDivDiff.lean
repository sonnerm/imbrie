import imbrie.QPBXWO

/-! # QPBXDivDiff · package KER-dd: `QPBXW.DivDiffFacts χ` for every cutoff

Route: the rule's `f_δ` is `δ⁻¹ G(δ⁻¹ x)` with `G t = χ(t)/t` (smooth, zero on `|t| < 1`,
`1/t` on `|t| > 2`), so everything reduces to `δ = 1` (`first_scale`, `second_scale`).
At `δ = 1`: decay `|G^{(k)}| ≤ C ρ^{k+1}`, `ρ = max(|t|,1)⁻¹` (compactness on `[-3,3]`, exact
formulas outside); the product bounds split into a far case (direct formula) and a near case
(mean-value form `first_le_of`, `second_le_of` from the integral representation of the divided
differences); zero-node forms from `G = 0` on `(-1,1)`.
`Birth.Stage.Cutoff` provides `ContDiff ⊤`, evenness, `χ = 0` on `|t| ≤ 1`, `χ = 1` on `|t| ≥ 2`;
that suffices, nothing is stuck. -/

set_option autoImplicit false
noncomputable section
open ImbrieModel ImbrieModel.RecordStage

namespace QPBXDivDiff

theorem second_symm (f : ℝ → ℝ) (x y z : ℝ) :
    second f x y z = second f y x z ∧ second f x y z = second f x z y := by
  have hs := fun a b c => second_sub f a b c
  have h1 := fun a b => first_sub f a b
  constructor
  · by_cases hxy : x = y
    · subst hxy; rfl
    by_cases hxz : x = z
    · subst hxz
      have e1 : second f x y x = (deriv f x - first f x y) / (x - y) := by simp [second, hxy]
      have e2 : second f y x x = (first f y x - first f x x) / (y - x) := by
        simp [second, Ne.symm hxy]
      rw [e1, e2, first_symm f y x]
      have : first f x x = deriv f x := by simp [first]
      rw [this]
      have : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      field_simp
      ring
    by_cases hyz : y = z
    · subst hyz
      have e1 : second f x y y = (first f x y - first f y y) / (x - y) := by simp [second, hxz]
      have e2 : second f y x y = (deriv f y - first f y x) / (y - x) := by
        simp [second, Ne.symm hxy]
      rw [e1, e2, first_symm f y x]
      have : first f y y = deriv f y := by simp [first]
      rw [this]
      have : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      field_simp
      ring
    · have e1 : second f x y z = (first f x y - first f z y) / (x - z) := by simp [second, hxz]
      have e2 : second f y x z = (first f y x - first f z x) / (y - z) := by simp [second, hyz]
      rw [e1, e2, first_symm f y x]
      have a1 : x - z ≠ 0 := sub_ne_zero.mpr hxz
      have a2 : y - z ≠ 0 := sub_ne_zero.mpr hyz
      have a3 : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have h3 := h1 x y; have h4 := h1 z y; have h5 := h1 z x
      rw [div_eq_div_iff a1 a2]
      linear_combination (-1) * h3 + h4 - h5
  · by_cases hyz : y = z
    · subst hyz; rfl
    by_cases hxz : x = z
    · subst hxz
      have hxy : x ≠ y := fun h => hyz h.symm
      have e1 : second f x y x = (deriv f x - first f x y) / (x - y) := by simp [second, hxy]
      have e2 : second f x x y = (first f x x - first f y x) / (x - y) := by
        simp [second, hxy]
      rw [e1, e2, first_symm f y x]
      have : first f x x = deriv f x := by simp [first]
      rw [this]
    by_cases hxy : x = y
    · subst hxy
      have e1 : second f x x z = (first f x x - first f z x) / (x - z) := by simp [second, hxz]
      have e2 : second f x z x = (deriv f x - first f x z) / (x - z) := by
        simp [second, hxz]
      rw [e1, e2, first_symm f z x]
      have : first f x x = deriv f x := by simp [first]
      rw [this]
    · have e1 : second f x y z = (first f x y - first f z y) / (x - z) := by simp [second, hxz]
      have e2 : second f x z y = (first f x z - first f y z) / (x - y) := by simp [second, hxy]
      rw [e1, e2, first_symm f y z]
      have a1 : x - z ≠ 0 := sub_ne_zero.mpr hxz
      have a3 : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have h3 := h1 x y; have h4 := h1 z y; have h5 := h1 x z
      rw [div_eq_div_iff a1 a3]
      linear_combination h3 - h5 - h4


section smooth
variable {f : ℝ → ℝ}

theorem cd_deriv (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

theorem cd_diff (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Differentiable ℝ f :=
  (contDiff_infty_iff_deriv.mp hf).1

theorem cd_cont (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Continuous f := (cd_diff hf).continuous

theorem first_eq_integral (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x y : ℝ) :
    first f x y = ∫ t in (0:ℝ)..1, deriv f (y + t * (x - y)) := by
  by_cases h : x = y
  · simp [first, h]
  · have hx : x - y ≠ 0 := sub_ne_zero.mpr h
    have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => f (y + t * (x - y)))
        (deriv f (y + t * (x - y)) * (x - y)) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => y + t * (x - y)) (x - y) t := by
        simpa using ((hasDerivAt_id t).mul_const (x - y)).const_add y
      exact (((cd_diff hf) _).hasDerivAt).comp t h1
    have hc : Continuous fun t : ℝ => deriv f (y + t * (x - y)) * (x - y) := by
      have := (cd_deriv hf).continuous
      fun_prop
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
    simp only [one_mul, zero_mul, add_zero] at this
    rw [intervalIntegral.integral_mul_const] at this
    rw [add_sub_cancel] at this
    simp only [first, h, ite_false]
    rw [div_eq_iff hx, this]


theorem first_le_of (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x y r M : ℝ) (hx : |x - y| ≤ r)
    (hM : ∀ ξ, |ξ - y| ≤ r → |deriv f ξ| ≤ M) : |first f x y| ≤ M := by
  rw [first_eq_integral hf]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun t : ℝ => deriv f (y + t * (x - y))) (C := M) (by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      apply hM
      rw [add_sub_cancel_left, abs_mul, abs_of_pos ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hx)
  simpa using this

/-- Lipschitz bound of `deriv f` from a bound on the second derivative. -/
theorem lip_deriv (hf : ContDiff ℝ (⊤ : ℕ∞) f) (y r M : ℝ)
    (hM : ∀ ξ, |ξ - y| ≤ r → |deriv (deriv f) ξ| ≤ M) (a b : ℝ) (ha : |a - y| ≤ r)
    (hb : |b - y| ≤ r) : |deriv f a - deriv f b| ≤ M * |a - b| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv f) (s := Set.Icc (y - r) (y + r))
    (x := b) (y := a) (C := M) (fun x _ => ((cd_diff (cd_deriv hf)) x))
    (fun ξ hξ => by
      rw [Real.norm_eq_abs]; apply hM
      rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2])
    (convex_Icc _ _) (by rw [abs_le] at hb; constructor <;> linarith [hb.1, hb.2])
    (by rw [abs_le] at ha; constructor <;> linarith [ha.1, ha.2])
  simpa [Real.norm_eq_abs] using this


theorem second_le_of (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x y z r M : ℝ) (hx : |x - y| ≤ r)
    (hz : |z - y| ≤ r) (hM : ∀ ξ, |ξ - y| ≤ r → |deriv (deriv f) ξ| ≤ M) :
    |second f x y z| ≤ M := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM y (by simpa using (le_trans (abs_nonneg _) hx)))
  have hcont : Continuous (deriv f) := (cd_deriv hf).continuous
  have pt : ∀ (w t : ℝ), 0 < t → t ≤ 1 → |w - y| ≤ r → |y + t * (w - y) - y| ≤ r := by
    intro w t h0 h1 hw
    rw [add_sub_cancel_left, abs_mul, abs_of_pos h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans hw
  have hi : ∀ w : ℝ, IntervalIntegrable (fun t : ℝ => deriv f (y + t * (w - y)))
      MeasureTheory.volume 0 1 := fun w => by
    have : Continuous fun t : ℝ => deriv f (y + t * (w - y)) := hcont.comp (by fun_prop)
    exact this.intervalIntegrable _ _
  by_cases hxz : x = z
  · subst hxz
    by_cases hxy : x = y
    · subst hxy
      simp only [second, ite_true]
      rw [abs_div]
      have := hM x hx
      have h2 : |(2:ℝ)| = 2 := abs_of_pos two_pos
      rw [h2]; linarith [abs_nonneg (deriv (deriv f) x)]
    · have hx0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
      simp only [second, ite_true, hxy, ite_false]
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hx0), first_eq_integral hf]
      have hint : deriv f x - ∫ t in (0:ℝ)..1, deriv f (y + t * (x - y)) =
          ∫ t in (0:ℝ)..1, (deriv f x - deriv f (y + t * (x - y))) := by
        rw [intervalIntegral.integral_sub (by simp) (hi x)]
        simp
      rw [hint]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
        (f := fun t : ℝ => deriv f x - deriv f (y + t * (x - y))) (C := M * |x - y|) (by
          intro t ht
          rw [Set.uIoc_of_le zero_le_one] at ht
          rw [Real.norm_eq_abs]
          refine le_trans (lip_deriv hf y r M hM x _ hx (pt x t ht.1 ht.2 hx)) ?_
          rw [show x - (y + t * (x - y)) = (1 - t) * (x - y) by ring, abs_mul,
            abs_of_nonneg (by linarith [ht.2])]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])) hM0)
      simpa [Real.norm_eq_abs, mul_comm] using this
  · have hx0 : x - z ≠ 0 := sub_ne_zero.mpr hxz
    simp only [second, hxz, ite_false]
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hx0), first_eq_integral hf, first_eq_integral hf,
      ← intervalIntegral.integral_sub (hi x) (hi z)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (f := fun t : ℝ => deriv f (y + t * (x - y)) - deriv f (y + t * (z - y)))
      (C := M * |x - z|) (by
        intro t ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [Real.norm_eq_abs]
        refine le_trans (lip_deriv hf y r M hM _ _ (pt x t ht.1 ht.2 hx) (pt z t ht.1 ht.2 hz)) ?_
        rw [show y + t * (x - y) - (y + t * (z - y)) = t * (x - z) by ring, abs_mul,
          abs_of_pos ht.1]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) ht.2) hM0)
    simpa [Real.norm_eq_abs, mul_comm] using this

end smooth


open ImbrieModel.Birth.Stage

/-- the `δ = 1` profile `χ(t)/t` -/
def G (c : Cutoff) (t : ℝ) : ℝ := c.χ t / t

/-- `ρ t = max(|t|,1)⁻¹` -/
def ρ (t : ℝ) : ℝ := (max |t| 1)⁻¹

theorem ρ_pos (t : ℝ) : 0 < ρ t := inv_pos.mpr (lt_of_lt_of_le one_pos (le_max_right _ _))

theorem G_flat_eventually (c : Cutoff) {t : ℝ} (ht : |t| < 1) : G c =ᶠ[nhds t] fun _ => 0 := by
  have : ∀ᶠ s in nhds t, |s| < 1 :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds ht))
  filter_upwards [this] with s hs
  simp [G, c.zero s hs.le]

theorem G_far_eventually (c : Cutoff) {t : ℝ} (ht : 2 < |t|) : G c =ᶠ[nhds t] fun s => s⁻¹ := by
  have : ∀ᶠ s in nhds t, 2 < |s| :=
    (continuous_abs.continuousAt.eventually (lt_mem_nhds ht))
  filter_upwards [this] with s hs
  simp [G, c.one s hs.le]

theorem G_smooth (c : Cutoff) : ContDiff ℝ (⊤ : ℕ∞) (G c) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (G_flat_eventually c (by simp))
  · exact c.smooth.contDiffAt.div contDiffAt_id ht

theorem G_flat (c : Cutoff) {t : ℝ} (ht : |t| < 1) :
    G c t = 0 ∧ deriv (G c) t = 0 ∧ deriv (deriv (G c)) t = 0 := by
  have h := G_flat_eventually c ht
  refine ⟨h.eq_of_nhds, ?_, ?_⟩
  · rw [h.deriv_eq]; simp
  · have : deriv (G c) =ᶠ[nhds t] fun _ => 0 := by
      have := h.eventuallyEq_nhds
      filter_upwards [this] with s hs
      rw [hs.deriv_eq]; simp
    rw [this.deriv_eq]; simp

theorem G_far (c : Cutoff) {t : ℝ} (ht : 2 < |t|) :
    G c t = t⁻¹ ∧ deriv (G c) t = -(t ^ 2)⁻¹ ∧ deriv (deriv (G c)) t = 2 / t ^ 3 := by
  have h := G_far_eventually c ht
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht; linarith
  refine ⟨h.eq_of_nhds, ?_, ?_⟩
  · rw [h.deriv_eq]; simp [deriv_inv]
  · have : deriv (G c) =ᶠ[nhds t] fun s => -(s ^ 2)⁻¹ := by
      filter_upwards [h.eventuallyEq_nhds, (continuous_abs.continuousAt.eventually (lt_mem_nhds ht))] with s hs hs2
      rw [hs.deriv_eq]; simp [deriv_inv]
    rw [this.deriv_eq]
    have hd : HasDerivAt (fun s : ℝ => -(s ^ 2)⁻¹) (2 / t ^ 3) t := by
      have := ((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht0)).neg
      convert this using 1
      simp only [Nat.cast_ofNat]
      field_simp
      ring
    exact hd.deriv


theorem ρ_ge (t : ℝ) (h : |t| ≤ 3) : 1 / 3 ≤ ρ t := by
  unfold ρ
  rw [one_div]
  apply inv_anti₀ (lt_of_lt_of_le one_pos (le_max_right _ _))
  exact max_le h (by norm_num)

theorem ρ_eq (t : ℝ) (h : 1 ≤ |t|) : ρ t = |t|⁻¹ := by
  unfold ρ; rw [max_eq_left h]

theorem G_decay (c : Cutoff) : ∃ C : ℝ, 2 ≤ C ∧ ∀ t : ℝ, |G c t| ≤ C * ρ t ∧
    |deriv (G c) t| ≤ C * ρ t ^ 2 ∧ |deriv (deriv (G c)) t| ≤ C * ρ t ^ 3 := by
  have hG := G_smooth c
  have h0 : Continuous (G c) := cd_cont hG
  have h1 : Continuous (deriv (G c)) := (cd_deriv hG).continuous
  have h2 : Continuous (deriv (deriv (G c))) := (cd_deriv (cd_deriv hG)).continuous
  obtain ⟨B0, hB0⟩ := (isCompact_Icc (a := (-3:ℝ)) (b := 3)).exists_bound_of_continuousOn h0.continuousOn
  obtain ⟨B1, hB1⟩ := (isCompact_Icc (a := (-3:ℝ)) (b := 3)).exists_bound_of_continuousOn h1.continuousOn
  obtain ⟨B2, hB2⟩ := (isCompact_Icc (a := (-3:ℝ)) (b := 3)).exists_bound_of_continuousOn h2.continuousOn
  refine ⟨max 2 (max (3 * B0) (max (9 * B1) (27 * B2))), le_max_left _ _, fun t => ?_⟩
  set C := max 2 (max (3 * B0) (max (9 * B1) (27 * B2))) with hC
  have hC2 : 2 ≤ C := le_max_left _ _
  have hC0 : 3 * B0 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC1 : 9 * B1 ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hC3 : 27 * B2 ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hCpos : 0 ≤ C := by linarith
  by_cases ht : |t| ≤ 3
  · have hmem : t ∈ Set.Icc (-3:ℝ) 3 := by rw [abs_le] at ht; exact ⟨ht.1, ht.2⟩
    have e0 := hB0 t hmem
    have e1 := hB1 t hmem
    have e2 := hB2 t hmem
    simp only [Real.norm_eq_abs] at e0 e1 e2
    have hr := ρ_ge t ht
    refine ⟨?_, ?_, ?_⟩
    · calc |G c t| ≤ B0 := e0
        _ = (3 * B0) * (1 / 3) := by ring
        _ ≤ C * ρ t := mul_le_mul hC0 hr (by norm_num) hCpos
    · have hr2 : (1 / 9 : ℝ) ≤ ρ t ^ 2 := by
        rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num]
        exact pow_le_pow_left₀ (by norm_num) hr 2
      calc |deriv (G c) t| ≤ B1 := e1
        _ = (9 * B1) * (1 / 9) := by ring
        _ ≤ C * ρ t ^ 2 := mul_le_mul hC1 hr2 (by norm_num) hCpos
    · have hr3 : (1 / 27 : ℝ) ≤ ρ t ^ 3 := by
        rw [show (1 / 27 : ℝ) = (1 / 3) ^ 3 by norm_num]
        exact pow_le_pow_left₀ (by norm_num) hr 3
      calc |deriv (deriv (G c)) t| ≤ B2 := e2
        _ = (27 * B2) * (1 / 27) := by ring
        _ ≤ C * ρ t ^ 3 := mul_le_mul hC3 hr3 (by norm_num) hCpos
  · rw [not_le] at ht
    obtain ⟨a, b, d⟩ := G_far c (by linarith)
    have hρe : ρ t = |t|⁻¹ := ρ_eq t (by linarith)
    have hp : 0 < |t| := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [a, abs_inv, hρe]
      calc |t|⁻¹ = 1 * |t|⁻¹ := (one_mul _).symm
        _ ≤ C * |t|⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hp.le)
    · rw [b, abs_neg, abs_inv, abs_pow, hρe, inv_pow]
      calc (|t| ^ 2)⁻¹ = 1 * (|t| ^ 2)⁻¹ := (one_mul _).symm
        _ ≤ C * (|t| ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · rw [d, abs_div, abs_pow, hρe, inv_pow, abs_of_pos (two_pos : (0:ℝ) < 2), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hC2 (by positivity)


/-- `A t = max(|t|,1)`, the inverse weight -/
def A (t : ℝ) : ℝ := max |t| 1

theorem A_one_le (t : ℝ) : 1 ≤ A t := le_max_right _ _
theorem A_pos (t : ℝ) : 0 < A t := lt_of_lt_of_le one_pos (A_one_le t)
theorem ρ_eq_A (t : ℝ) : ρ t = (A t)⁻¹ := rfl

theorem A_lip (t s : ℝ) : A t ≤ A s + |t - s| := by
  unfold A
  refine max_le ?_ ?_
  · have := abs_sub_abs_le_abs_sub t s
    have h2 := le_max_left |s| 1
    linarith
  · have := le_max_right |s| 1
    linarith [abs_nonneg (t - s)]

theorem ρ_add (x y : ℝ) : ρ x + ρ y = (A x + A y) * ρ x * ρ y := by
  have hx := A_pos x; have hy := A_pos y
  rw [ρ_eq_A, ρ_eq_A]; field_simp; ring

/-- two points that are near (relative to their weights) have comparable weights and every
point `ξ` within that distance of `y` has weight at least `5/7 A y`. -/
theorem near_facts (u y ξ : ℝ) (h : 8 * |u - y| < A u + A y) (hξ : |ξ - y| ≤ |u - y|) :
    7 * A u < 9 * A y ∧ 7 * A y < 9 * A u ∧ 5 * A y < 7 * A ξ := by
  have h1 := A_lip u y
  have h2 := A_lip y u
  rw [abs_sub_comm y u] at h2
  have h3 := A_lip y ξ
  rw [abs_sub_comm y ξ] at h3
  refine ⟨by linarith, by linarith, by linarith⟩

theorem ρ_le_of (t s : ℝ) (hs : 0 < s) (h : s ≤ A t) : ρ t ≤ s⁻¹ := by
  rw [ρ_eq_A]; exact inv_anti₀ hs h

theorem ρ_comp (u y : ℝ) (h : 7 * A u ≤ 9 * A y) : ρ y ≤ 9 / 7 * ρ u := by
  have hu := A_pos u; have hy := A_pos y
  rw [ρ_eq_A, ρ_eq_A, show 9 / 7 * (A u)⁻¹ = (9 / 7) / A u by ring, le_div_iff₀ hu,
    inv_mul_eq_div, div_le_iff₀ hy]
  linarith

theorem ρ_xi (y ξ : ℝ) (h : 5 * A y < 7 * A ξ) : ρ ξ ≤ 7 / 5 * ρ y := by
  have h5 : ρ ξ ≤ (5 / 7 * A y)⁻¹ :=
    ρ_le_of ξ _ (by have := A_pos y; positivity) (by linarith)
  rw [mul_inv, show (5 / 7 : ℝ)⁻¹ = 7 / 5 by norm_num] at h5
  rw [ρ_eq_A y]; exact h5

theorem G_first_le (c : Cutoff) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ, |first (G c) x y| ≤ K * ρ x * ρ y := by
  obtain ⟨C, hC2, hC⟩ := G_decay c
  have hC0 : 0 ≤ C := by linarith
  refine ⟨8 * C, by linarith, fun x y => ?_⟩
  have hρx := ρ_pos x; have hρy := ρ_pos y
  have hAx := A_pos x; have hAy := A_pos y
  by_cases hfar : A x + A y ≤ 8 * |x - y|
  · have hxy : x ≠ y := by
      rintro rfl
      simp at hfar; linarith
    have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    simp only [first, hxy, ite_false]
    rw [abs_div, div_le_iff₀ hd]
    have e1 := (hC x).1; have e2 := (hC y).1
    have h3 := ρ_add x y
    have h4 : (A x + A y) * (ρ x * ρ y) ≤ 8 * |x - y| * (ρ x * ρ y) :=
      mul_le_mul_of_nonneg_right hfar (mul_pos hρx hρy).le
    calc |G c x - G c y| ≤ |G c x| + |G c y| := abs_sub _ _
      _ ≤ C * ρ x + C * ρ y := add_le_add e1 e2
      _ = C * ((A x + A y) * (ρ x * ρ y)) := by rw [← mul_add, h3]; ring
      _ ≤ C * (8 * |x - y| * (ρ x * ρ y)) := mul_le_mul_of_nonneg_left h4 hC0
      _ = 8 * C * ρ x * ρ y * |x - y| := by ring
  · rw [not_le] at hfar
    obtain ⟨n1, n2, -⟩ := near_facts x y y hfar (by simp)
    have key := first_le_of (G_smooth c) x y |x - y| (3 * C * ρ x * ρ y) le_rfl (by
      intro ξ hξ
      obtain ⟨-, -, n3⟩ := near_facts x y ξ hfar hξ
      have h6 : ρ ξ ≤ 7 / 5 * ρ y := ρ_xi y ξ n3
      have h7 : ρ y ≤ 9 / 7 * ρ x := ρ_comp x y n1.le
      refine le_trans (hC ξ).2.1 ?_
      have hρξ := ρ_pos ξ
      have hsq : ρ ξ ^ 2 ≤ (7 / 5 * ρ y) ^ 2 := pow_le_pow_left₀ hρξ.le h6 2
      have h8 : ρ y ^ 2 ≤ (9 / 7) * (ρ x * ρ y) := by
        rw [sq]
        exact (mul_le_mul_of_nonneg_right h7 hρy.le).trans_eq (by ring)
      have hP0 : 0 ≤ C * (ρ x * ρ y) := mul_nonneg hC0 (mul_pos hρx hρy).le
      calc C * ρ ξ ^ 2 ≤ C * (7 / 5 * ρ y) ^ 2 := mul_le_mul_of_nonneg_left hsq hC0
        _ = (49 / 25) * C * ρ y ^ 2 := by ring
        _ ≤ (49 / 25) * C * ((9 / 7) * (ρ x * ρ y)) :=
          mul_le_mul_of_nonneg_left h8 (by linarith)
        _ = (63 / 25) * (C * (ρ x * ρ y)) := by ring
        _ ≤ 3 * (C * (ρ x * ρ y)) := by linarith
        _ = 3 * C * ρ x * ρ y := by ring)
    have hP0 : 0 ≤ C * (ρ x * ρ y) := mul_nonneg hC0 (mul_pos hρx hρy).le
    calc |first (G c) x y| ≤ 3 * (C * (ρ x * ρ y)) := key.trans_eq (by ring)
      _ ≤ 8 * (C * (ρ x * ρ y)) := by linarith
      _ = 8 * C * ρ x * ρ y := by ring

theorem G_first_zero (c : Cutoff) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, |first (G c) 0 y| ≤ K * ρ y ^ 2 := by
  obtain ⟨C, hC2, hC⟩ := G_decay c
  have hC0 : 0 ≤ C := by linarith
  refine ⟨C, hC0, fun y => ?_⟩
  have hρy := ρ_pos y
  by_cases hy : |y| < 1
  · by_cases hy0 : y = 0
    · subst hy0
      have h1 := (G_flat c (t := 0) (by simp)).2.1
      simp only [first, ite_true, h1, abs_zero]
      positivity
    · have h0 := (G_flat c (t := 0) (by simp)).1
      simp only [first, Ne.symm hy0, ite_false, h0, (G_flat c hy).1, sub_self, zero_div, abs_zero]
      positivity
  · rw [not_lt] at hy
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy; linarith
    have hd : 0 < |y| := abs_pos.mpr hy0
    have h0 := (G_flat c (t := 0) (by simp)).1
    simp only [first, Ne.symm hy0, ite_false, h0, zero_sub, abs_div, abs_neg]
    rw [div_le_iff₀ hd]
    have e := (hC y).1
    have hρ := ρ_eq y hy
    have h1 : ρ y * |y| = 1 := by rw [hρ]; exact inv_mul_cancel₀ hd.ne'
    calc |G c y| ≤ C * ρ y := e
      _ = C * ρ y * (ρ y * |y|) := by rw [h1, mul_one]
      _ = C * ρ y ^ 2 * |y| := by ring


theorem G_second_le (c : Cutoff) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y z : ℝ,
    |second (G c) x y z| ≤ K * ρ x * ρ y * ρ z := by
  obtain ⟨C, hC2, hC⟩ := G_decay c
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨K1, hK1, hF⟩ := G_first_le c
  refine ⟨8 * K1 + 5 * C, by linarith, fun x y z => ?_⟩
  have hρx := ρ_pos x; have hρy := ρ_pos y; have hρz := ρ_pos z
  have hP := mul_pos (mul_pos hρx hρy) hρz
  have hAx := A_pos x; have hAy := A_pos y; have hAz := A_pos z
  by_cases hxy : A x + A y ≤ 8 * |x - y|
  · have hne : x ≠ y := by
      rintro rfl
      simp at hxy; linarith
    have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
    rw [(second_symm (G c) x y z).2]
    simp only [second, hne, ite_false]
    rw [abs_div, div_le_iff₀ hd]
    have e1 := hF x z; have e2 := hF y z
    have h3 := ρ_add x y
    have h4 : (A x + A y) * (ρ x * ρ y * ρ z) ≤ 8 * |x - y| * (ρ x * ρ y * ρ z) :=
      mul_le_mul_of_nonneg_right hxy hP.le
    have h5 : K1 * ρ x * ρ z + K1 * ρ y * ρ z = K1 * ((A x + A y) * (ρ x * ρ y * ρ z)) := by
      rw [show K1 * ρ x * ρ z + K1 * ρ y * ρ z = K1 * ρ z * (ρ x + ρ y) by ring, h3]; ring
    have hPd : 0 ≤ C * (ρ x * ρ y * ρ z * |x - y|) := mul_nonneg hC0 (mul_pos hP hd).le
    calc |first (G c) x z - first (G c) y z|
        ≤ |first (G c) x z| + |first (G c) y z| := abs_sub _ _
      _ ≤ K1 * ρ x * ρ z + K1 * ρ y * ρ z := add_le_add e1 e2
      _ = K1 * ((A x + A y) * (ρ x * ρ y * ρ z)) := h5
      _ ≤ K1 * (8 * |x - y| * (ρ x * ρ y * ρ z)) := mul_le_mul_of_nonneg_left h4 hK1
      _ ≤ K1 * (8 * |x - y| * (ρ x * ρ y * ρ z)) + 5 * (C * (ρ x * ρ y * ρ z * |x - y|)) := by linarith
      _ = (8 * K1 + 5 * C) * ρ x * ρ y * ρ z * |x - y| := by ring
  by_cases hyz : A y + A z ≤ 8 * |y - z|
  · have hne : y ≠ z := by
      rintro rfl
      simp at hyz; linarith
    have hd : 0 < |y - z| := abs_pos.mpr (sub_ne_zero.mpr hne)
    rw [(second_symm (G c) x y z).1]
    simp only [second, hne, ite_false]
    rw [abs_div, div_le_iff₀ hd]
    have e1 := hF y x; have e2 := hF z x
    have h3 := ρ_add y z
    have h4 : (A y + A z) * (ρ x * ρ y * ρ z) ≤ 8 * |y - z| * (ρ x * ρ y * ρ z) :=
      mul_le_mul_of_nonneg_right hyz hP.le
    have h5 : K1 * ρ y * ρ x + K1 * ρ z * ρ x = K1 * ((A y + A z) * (ρ x * ρ y * ρ z)) := by
      rw [show K1 * ρ y * ρ x + K1 * ρ z * ρ x = K1 * ρ x * (ρ y + ρ z) by ring, h3]; ring
    have hPd : 0 ≤ C * (ρ x * ρ y * ρ z * |y - z|) := mul_nonneg hC0 (mul_pos hP hd).le
    calc |first (G c) y x - first (G c) z x|
        ≤ |first (G c) y x| + |first (G c) z x| := abs_sub _ _
      _ ≤ K1 * ρ y * ρ x + K1 * ρ z * ρ x := add_le_add e1 e2
      _ = K1 * ((A y + A z) * (ρ x * ρ y * ρ z)) := h5
      _ ≤ K1 * (8 * |y - z| * (ρ x * ρ y * ρ z)) := mul_le_mul_of_nonneg_left h4 hK1
      _ ≤ K1 * (8 * |y - z| * (ρ x * ρ y * ρ z)) + 5 * (C * (ρ x * ρ y * ρ z * |y - z|)) := by linarith
      _ = (8 * K1 + 5 * C) * ρ x * ρ y * ρ z * |y - z| := by ring
  · rw [not_le] at hxy hyz
    have hyz' : 8 * |z - y| < A z + A y := by rw [abs_sub_comm, add_comm]; exact hyz
    obtain ⟨nx1, nx2, -⟩ := near_facts x y y hxy (by simp)
    obtain ⟨nz1, nz2, -⟩ := near_facts z y y hyz' (by simp)
    have hx7 := ρ_comp x y nx1.le
    have hz7 := ρ_comp z y nz1.le
    have hM : ∀ r : ℝ, |x - y| ≤ r → |z - y| ≤ r → (∀ ξ, |ξ - y| ≤ r → 5 * A y < 7 * A ξ) →
        |second (G c) x y z| ≤ (8 * K1 + 5 * C) * ρ x * ρ y * ρ z := by
      intro r hx hz hξ
      have hkey := second_le_of (G_smooth c) x y z r (5 * C * ρ x * ρ y * ρ z) hx hz (by
        intro ξ hξ'
        have h6 : ρ ξ ≤ 7 / 5 * ρ y := ρ_xi y ξ (hξ ξ hξ')
        have hρξ := ρ_pos ξ
        refine le_trans (hC ξ).2.2 ?_
        have h3 : ρ ξ ^ 3 ≤ (7 / 5 * ρ y) ^ 3 := pow_le_pow_left₀ hρξ.le h6 3
        have h9 : ρ y ^ 3 ≤ (9 / 7 * ρ x) * ρ y * (9 / 7 * ρ z) := by
          have hsq : ρ y * ρ y ≤ (9 / 7 * ρ x) * (9 / 7 * ρ z) :=
            mul_le_mul hx7 hz7 hρy.le (by positivity)
          calc ρ y ^ 3 = (ρ y * ρ y) * ρ y := by ring
            _ ≤ ((9 / 7 * ρ x) * (9 / 7 * ρ z)) * ρ y := mul_le_mul_of_nonneg_right hsq hρy.le
            _ = (9 / 7 * ρ x) * ρ y * (9 / 7 * ρ z) := by ring
        have hCP : 0 ≤ C * (ρ x * ρ y * ρ z) := mul_nonneg hC0 hP.le
        calc C * ρ ξ ^ 3 ≤ C * (7 / 5 * ρ y) ^ 3 := mul_le_mul_of_nonneg_left h3 hC0
          _ = (343 / 125) * C * ρ y ^ 3 := by ring
          _ ≤ (343 / 125) * C * ((9 / 7 * ρ x) * ρ y * (9 / 7 * ρ z)) :=
            mul_le_mul_of_nonneg_left h9 (by linarith)
          _ = (567 / 125) * (C * (ρ x * ρ y * ρ z)) := by ring
          _ ≤ 5 * (C * (ρ x * ρ y * ρ z)) := by linarith
          _ = 5 * C * ρ x * ρ y * ρ z := by ring)
      have hKP : 0 ≤ K1 * (ρ x * ρ y * ρ z) := mul_nonneg hK1 hP.le
      calc |second (G c) x y z| ≤ 5 * C * ρ x * ρ y * ρ z := hkey
        _ ≤ 5 * C * ρ x * ρ y * ρ z + 8 * (K1 * (ρ x * ρ y * ρ z)) := by linarith
        _ = (8 * K1 + 5 * C) * ρ x * ρ y * ρ z := by ring
    rcases le_total |x - y| |z - y| with h | h
    · refine hM |z - y| h le_rfl (fun ξ hξ => ?_)
      exact (near_facts z y ξ hyz' hξ).2.2
    · refine hM |x - y| le_rfl h (fun ξ hξ => ?_)
      exact (near_facts x y ξ hxy hξ).2.2


theorem first_flat (c : Cutoff) {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) : first (G c) a b = 0 := by
  unfold first
  split_ifs
  · exact (G_flat c ha).2.1
  · rw [(G_flat c ha).1, (G_flat c hb).1]; simp

theorem second_flat (c : Cutoff) {x y z : ℝ} (hx : |x| < 1) (hy : |y| < 1) (hz : |z| < 1) :
    second (G c) x y z = 0 := by
  unfold second
  split_ifs
  · exact (by rw [(G_flat c hx).2.2]; simp)
  · rw [(G_flat c hx).2.1, first_flat c hx hy]; simp
  · rw [first_flat c hx hy, first_flat c hz hy]; simp

theorem G_second_zero (c : Cutoff) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y z : ℝ,
    |second (G c) 0 y z| ≤ K * ρ y * ρ z * (ρ y + ρ z) := by
  obtain ⟨K1, hK1, hF⟩ := G_first_le c
  obtain ⟨K0, hK0, hZ⟩ := G_first_zero c
  have aux : ∀ y z : ℝ, 1 ≤ |z| →
      |second (G c) 0 y z| ≤ (K0 + K1) * ρ y * ρ z * (ρ y + ρ z) := by
    intro y z hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
    have hd : 0 < |z| := abs_pos.mpr hz0
    have hρz := ρ_pos z; have hρy := ρ_pos y
    have hz1 : ρ z * |z| = 1 := by rw [ρ_eq z hz]; exact inv_mul_cancel₀ hd.ne'
    simp only [second, Ne.symm hz0, ite_false]
    rw [abs_div, div_le_iff₀ (by simpa using hd)]
    have e1 := hZ y
    have e2 := hF z y
    simp only [zero_sub, abs_neg]
    have key : (K0 + K1) * ρ y * ρ z * (ρ y + ρ z) * |z| = (K0 + K1) * ρ y * (ρ y + ρ z) := by
      linear_combination ((K0 + K1) * ρ y * (ρ y + ρ z)) * hz1
    rw [key]
    have h0 : 0 ≤ K0 * (ρ y * ρ z) := mul_nonneg hK0 (mul_pos hρy hρz).le
    have h1 : 0 ≤ K1 * (ρ y * ρ y) := mul_nonneg hK1 (mul_pos hρy hρy).le
    calc |first (G c) 0 y - first (G c) z y|
        ≤ |first (G c) 0 y| + |first (G c) z y| := abs_sub _ _
      _ ≤ K0 * ρ y ^ 2 + K1 * ρ z * ρ y := add_le_add e1 e2
      _ ≤ K0 * ρ y ^ 2 + K1 * ρ z * ρ y + K0 * (ρ y * ρ z) + K1 * (ρ y * ρ y) := by linarith
      _ = (K0 + K1) * ρ y * (ρ y + ρ z) := by ring
  refine ⟨K0 + K1, by linarith, fun y z => ?_⟩
  by_cases hz : 1 ≤ |z|
  · exact aux y z hz
  · by_cases hy : 1 ≤ |y|
    · rw [(second_symm (G c) 0 y z).2]
      exact (aux z y hy).trans_eq (by ring)
    · rw [not_le] at hy hz
      rw [second_flat c (by simp) hy hz, abs_zero]
      have := ρ_pos y; have := ρ_pos z
      positivity


theorem G_second_zero2 (c : Cutoff) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℝ,
    |second (G c) 0 0 z| ≤ K * ρ z ^ 3 := by
  obtain ⟨K0, hK0, hZ⟩ := G_first_zero c
  refine ⟨K0, hK0, fun z => ?_⟩
  have hρz := ρ_pos z
  by_cases hz : 1 ≤ |z|
  · have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
    have hd : 0 < |z| := abs_pos.mpr hz0
    have hz1 : ρ z * |z| = 1 := by rw [ρ_eq z hz]; exact inv_mul_cancel₀ hd.ne'
    have h0 : first (G c) 0 0 = 0 := by
      simp only [first, ite_true, (G_flat c (t := 0) (by simp)).2.1]
    simp only [second, Ne.symm hz0, ite_false, h0, zero_sub, abs_div, abs_neg]
    rw [div_le_iff₀ hd, first_symm (G c) z 0]
    have e := hZ z
    have key : K0 * ρ z ^ 3 * |z| = K0 * ρ z ^ 2 := by
      linear_combination (K0 * ρ z ^ 2) * hz1
    rw [key]
    exact e
  · rw [not_le] at hz
    rw [second_flat c (by simp) (by simp) hz, abs_zero]
    positivity


section scale
variable (F : ℝ → ℝ) (k d : ℝ)

theorem deriv_scale (x : ℝ) : deriv (fun x => k * F (d * x)) x = k * d * deriv F (d * x) := by
  rw [deriv_const_mul_field']
  show k * deriv (fun x => F (d * x)) x = _
  rw [deriv_comp_mul_left]; simp [mul_assoc]

theorem deriv_deriv_scale (x : ℝ) :
    deriv (deriv (fun x => k * F (d * x))) x = k * d * d * deriv (deriv F) (d * x) := by
  have : deriv (fun x => k * F (d * x)) = fun x => (k * d) * deriv F (d * x) := by
    funext x; rw [deriv_scale]
  rw [this, deriv_scale]

theorem first_scale (hd : d ≠ 0) (x y : ℝ) :
    first (fun x => k * F (d * x)) x y = k * d * first F (d * x) (d * y) := by
  by_cases h : x = y
  · subst h; simp [first, deriv_scale]
  · have h' : d * x ≠ d * y := fun e => h (mul_left_cancel₀ hd e)
    have h1 : x - y ≠ 0 := sub_ne_zero.mpr h
    have h2 : d * x - d * y ≠ 0 := sub_ne_zero.mpr h'
    simp only [first, h, h', ite_false]
    field_simp

theorem second_scale (hd : d ≠ 0) (x y z : ℝ) :
    second (fun x => k * F (d * x)) x y z = k * d * d * second F (d * x) (d * y) (d * z) := by
  have hne : ∀ a b : ℝ, (d * a = d * b ↔ a = b) := fun a b =>
    ⟨fun e => mul_left_cancel₀ hd e, fun e => by rw [e]⟩
  unfold second
  by_cases hxz : x = z
  · subst hxz
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true]
      rw [deriv_deriv_scale]; ring
    · have h1 : x - y ≠ 0 := sub_ne_zero.mpr hxy
      simp only [hne, hxy, ite_false, ite_true, deriv_scale, first_scale F k d hd]
      field_simp
  · have h1 : x - z ≠ 0 := sub_ne_zero.mpr hxz
    simp only [hne, hxz, ite_false, first_scale F k d hd]
    field_simp

end scale


theorem fW_eq (c : Cutoff) {δ : ℝ} (hδ : 0 < δ) :
    PX.fW c δ = fun x => δ⁻¹ * G c (δ⁻¹ * x) := by
  funext x
  simp only [PX.fW, hδ.ne', ite_false, Cutoff.fδ, G]
  by_cases hx : x = 0
  · simp [hx]
  · field_simp

theorem rowF_eq {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : QPBXW.rowF δ x = δ⁻¹ * ρ (δ⁻¹ * x) := by
  unfold QPBXW.rowF ρ
  have : max |x| δ = δ * max |δ⁻¹ * x| 1 := by
    rw [mul_max_of_nonneg _ _ hδ.le, abs_mul, abs_of_pos (inv_pos.mpr hδ), ← mul_assoc,
      mul_inv_cancel₀ hδ.ne', one_mul, mul_one]
  rw [this, mul_inv]

theorem divDiffFacts (c : Cutoff) : QPBXW.DivDiffFacts c := by
  obtain ⟨C, hC2, hC⟩ := G_decay c
  obtain ⟨K1, hK1, hF⟩ := G_first_le c
  obtain ⟨K0, hK0, hZ⟩ := G_first_zero c
  obtain ⟨K2, hK2, hS⟩ := G_second_le c
  obtain ⟨Kz, hKz, hSz⟩ := G_second_zero c
  obtain ⟨Kz2, hKz2, hSz2⟩ := G_second_zero2 c
  refine ⟨?_, ⟨C, ?_⟩, ⟨K1, ?_⟩, ⟨K0, ?_⟩, ?_, ⟨K2, ?_⟩, ⟨Kz, ?_⟩, ⟨Kz2, ?_⟩⟩
  · intro δ x hδ hx
    simp only [PX.fW, hδ.ne', ite_false, Cutoff.fδ]
    rw [c.zero _ (by rw [abs_div, abs_of_pos hδ, div_le_one hδ]; exact hx)]
    simp
  · intro δ x hδ
    have hu : 0 < δ⁻¹ := inv_pos.mpr hδ
    rw [fW_eq c hδ, abs_mul, abs_of_pos hu]
    simp only [rowF_eq hδ]
    exact (mul_le_mul_of_nonneg_left (hC (δ⁻¹ * x)).1 hu.le).trans_eq (by ring)
  · intro δ x y hδ
    have hu : 0 < δ⁻¹ := inv_pos.mpr hδ
    rw [fW_eq c hδ, first_scale _ _ _ hu.ne', abs_mul, abs_of_pos (mul_pos hu hu)]
    simp only [rowF_eq hδ]
    exact (mul_le_mul_of_nonneg_left (hF (δ⁻¹ * x) (δ⁻¹ * y)) (mul_pos hu hu).le).trans_eq (by ring)
  · intro δ y hδ
    have hu : 0 < δ⁻¹ := inv_pos.mpr hδ
    rw [fW_eq c hδ, first_scale _ _ _ hu.ne', abs_mul, abs_of_pos (mul_pos hu hu)]
    simp only [rowF_eq hδ, mul_zero]
    exact (mul_le_mul_of_nonneg_left (hZ (δ⁻¹ * y)) (mul_pos hu hu).le).trans_eq (by ring)
  · intro δ x y z hδ
    exact second_symm _ x y z
  · intro δ x y z hδ
    have hu : 0 < δ⁻¹ := inv_pos.mpr hδ
    rw [fW_eq c hδ, second_scale _ _ _ hu.ne', abs_mul,
      abs_of_pos (mul_pos (mul_pos hu hu) hu)]
    simp only [rowF_eq hδ]
    exact (mul_le_mul_of_nonneg_left (hS (δ⁻¹ * x) (δ⁻¹ * y) (δ⁻¹ * z))
      (mul_pos (mul_pos hu hu) hu).le).trans_eq (by ring)
  · intro δ y z hδ
    have hu : 0 < δ⁻¹ := inv_pos.mpr hδ
    rw [fW_eq c hδ, second_scale _ _ _ hu.ne', abs_mul,
      abs_of_pos (mul_pos (mul_pos hu hu) hu)]
    simp only [rowF_eq hδ, mul_zero]
    exact (mul_le_mul_of_nonneg_left (hSz (δ⁻¹ * y) (δ⁻¹ * z))
      (mul_pos (mul_pos hu hu) hu).le).trans_eq (by ring)
  · intro δ z hδ
    have hu : 0 < δ⁻¹ := inv_pos.mpr hδ
    rw [fW_eq c hδ, second_scale _ _ _ hu.ne', abs_mul,
      abs_of_pos (mul_pos (mul_pos hu hu) hu)]
    simp only [rowF_eq hδ, mul_zero]
    exact (mul_le_mul_of_nonneg_left (hSz2 (δ⁻¹ * z))
      (mul_pos (mul_pos hu hu) hu).le).trans_eq (by ring)

end QPBXDivDiff
