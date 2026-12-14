import imbrie.BirthStage

/-! # QUJetCalc · the scalar calculus of the prefix inverse `f_δ(x) = χ(x/δ)/x`

Round QA (against upstream), goal 12 (`dr`), prefix `QUJet`. Log: `QU_JET_log.md`.

For a cutoff `χ` (`Birth.Stage.Cutoff`: smooth, even, `0` on `[-1, 1]`, `1` off `(-2, 2)`) with
`|χ| ≤ C` and `|χ'| ≤ C₁` on `ℝ`:

* `abs_fδ_le`: `|f_δ(x)| ≤ C/δ` (`δ > 0`);
* **`hasDerivAt_fδ_comp`** (the jet of the prefix inverse along a line): if the window `δ(u)` and the
  gap `g(u)` are differentiable at `u₀` and `δ(u₀) > 0`, then `u ↦ f_{δ(u)}(g(u))` is differentiable
  at `u₀` with derivative `F'`, `|F'| δ(u₀)² ≤ C₁|g'| + C₁|δ'| + C|g'|` (also through `g(u₀) = 0`:
  there `f_δ ∘ g` vanishes near `u₀`);
* **`abs_deriv_fδ_le`**: `|∂ₓ f_δ(x)| ≤ (C₁ + C)/δ²`;
* explicit constants for any cutoff: `c0 χ = max (sup_{[-2,2]} |χ|) 1`, `c1 χ = sup_{[-2,2]} |χ'|`
  bound `|χ|`, `|χ'|` on all of `ℝ` (`abs_le_c0`, `abs_deriv_le_c1`), so
  `|∂ₓ f_δ| ≤ (c1 χ + c0 χ)/δ²` (`abs_deriv_fδ_le_c`);
* for the cutoff of the actual family (`Cutoff.witness`, `χ(t) = smoothTransition(t² − 1)`):
  `|χ| ≤ 1` (`witness_abs_le`) and **`|χ'| ≤ 24`** (`witness_abs_deriv_le`, from
  `|smoothTransition'| ≤ 8`, `st_abs_deriv_le`).
-/

set_option autoImplicit false

noncomputable section
open Set Topology

namespace QUJetCalc
open ImbrieModel.Birth.Stage (Cutoff)

/-! ## 1. A cutoff near the flat parts -/

section General
variable (χ : Cutoff)

theorem eventually_zero {t : ℝ} (ht : |t| < 1) : χ.χ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
  have h : ∀ᶠ s in 𝓝 t, |s| < 1 := (continuous_abs.tendsto t).eventually (Iio_mem_nhds ht)
  filter_upwards [h] with s hs
  exact χ.zero s hs.le

theorem deriv_eq_zero {t : ℝ} (ht : |t| < 1) : deriv χ.χ t = 0 := by
  rw [(eventually_zero χ ht).deriv_eq, deriv_const]

theorem eventually_one {t : ℝ} (ht : 2 < |t|) : χ.χ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
  have h : ∀ᶠ s in 𝓝 t, 2 < |s| := (continuous_abs.tendsto t).eventually (Ioi_mem_nhds ht)
  filter_upwards [h] with s hs
  exact χ.one s hs.le

theorem deriv_eq_zero_of_two_lt {t : ℝ} (ht : 2 < |t|) : deriv χ.χ t = 0 := by
  rw [(eventually_one χ ht).deriv_eq, deriv_const]

theorem contDiff_one : ContDiff ℝ 1 χ.χ := χ.smooth.of_le (by exact_mod_cast le_top)

theorem differentiable : Differentiable ℝ χ.χ := (contDiff_one χ).differentiable one_ne_zero

theorem hasDerivAt (t : ℝ) : HasDerivAt χ.χ (deriv χ.χ t) t :=
  ((differentiable χ) t).hasDerivAt

theorem continuous_deriv : Continuous (deriv χ.χ) :=
  (contDiff_one χ).continuous_deriv le_rfl

/-! ## 2. The value and the jet of `f_δ` -/

/-- **`|f_δ(x)| ≤ C/δ`.** -/
theorem abs_fδ_le {C δ : ℝ} (hC : ∀ t, |χ.χ t| ≤ C) (hδ : 0 < δ) (x : ℝ) :
    |χ.fδ δ x| ≤ C / δ := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  unfold Cutoff.fδ
  by_cases h : |x| ≤ δ
  · rw [χ.zero _ (by rw [abs_div, abs_of_pos hδ]; exact (div_le_one hδ).2 h), zero_div, abs_zero]
    exact div_nonneg C0 hδ.le
  · push Not at h
    rw [abs_div]
    exact div_le_div₀ C0 (hC _) hδ h.le

/-- **The jet of the prefix inverse along a line.** `F(u) = f_{δ(u)}(g(u)) = χ(g/δ)/g` with `δ`, `g`
differentiable at `u₀`, `δ(u₀) > 0`: `F` is differentiable at `u₀` and
`|F'(u₀)| δ(u₀)² ≤ C₁|g'| + C₁|δ'| + C|g'|`. -/
theorem hasDerivAt_fδ_comp {C C₁ : ℝ} (hC : ∀ t, |χ.χ t| ≤ C) (hC1 : ∀ t, |deriv χ.χ t| ≤ C₁)
    {δ g : ℝ → ℝ} {δ' g' u₀ : ℝ} (hδ : HasDerivAt δ δ' u₀) (hg : HasDerivAt g g' u₀)
    (hδ0 : 0 < δ u₀) :
    ∃ F', HasDerivAt (fun u => χ.fδ (δ u) (g u)) F' u₀ ∧
      |F'| * δ u₀ ^ 2 ≤ C₁ * |g'| + C₁ * |δ'| + C * |g'| := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have C10 : 0 ≤ C₁ := (abs_nonneg _).trans (hC1 0)
  have hb : 0 ≤ C₁ * |g'| + C₁ * |δ'| + C * |g'| := by positivity
  by_cases h0 : g u₀ = 0
  · refine ⟨0, ?_, by rw [abs_zero, zero_mul]; exact hb⟩
    have hq : ContinuousAt (fun u => g u / δ u) u₀ :=
      hg.continuousAt.div hδ.continuousAt hδ0.ne'
    have h1 : |g u₀ / δ u₀| < 1 := by rw [h0, zero_div, abs_zero]; exact one_pos
    have hlt : ∀ᶠ u in 𝓝 u₀, |g u / δ u| < 1 :=
      ((continuous_abs.tendsto _).comp hq).eventually (Iio_mem_nhds h1)
    have he : (fun u => χ.fδ (δ u) (g u)) =ᶠ[𝓝 u₀] fun _ => (0 : ℝ) := by
      filter_upwards [hlt] with u hu
      show χ.χ (g u / δ u) / g u = 0
      rw [χ.zero _ hu.le, zero_div]
    exact (hasDerivAt_const u₀ (0 : ℝ)).congr_of_eventuallyEq he
  · have hq : HasDerivAt (fun u => g u / δ u) ((g' * δ u₀ - g u₀ * δ') / δ u₀ ^ 2) u₀ :=
      hg.fun_div hδ hδ0.ne'
    have hcq : HasDerivAt (fun u => χ.χ (g u / δ u))
        (deriv χ.χ (g u₀ / δ u₀) * ((g' * δ u₀ - g u₀ * δ') / δ u₀ ^ 2)) u₀ :=
      (hasDerivAt χ (g u₀ / δ u₀)).comp u₀ hq
    have hF := hcq.fun_div hg h0
    refine ⟨_, hF, ?_⟩
    set a := deriv χ.χ (g u₀ / δ u₀) with ha_def
    set b := χ.χ (g u₀ / δ u₀) with hb_def
    set G := g u₀ with hG
    set D := δ u₀ with hD
    by_cases hq1 : |G / D| < 1
    · have ha0 : a = 0 := deriv_eq_zero χ hq1
      have hb0 : b = 0 := χ.zero _ hq1.le
      rw [ha0, hb0, zero_mul, zero_mul, zero_mul, sub_zero, zero_div, abs_zero, zero_mul]
      exact hb
    · push Not at hq1
      have hGD : D ≤ |G| := by
        rw [abs_div, abs_of_pos hδ0, le_div_iff₀ hδ0, one_mul] at hq1
        exact hq1
      have hGpos : 0 < |G| := hδ0.trans_le hGD
      have hr0 : 0 ≤ |D / G| := abs_nonneg _
      have hr1 : |D / G| ≤ 1 := by
        rw [abs_div, abs_of_pos hδ0, div_le_one hGpos]
        exact hGD
      have key : (a * ((g' * D - G * δ') / D ^ 2) * G - b * g') / G ^ 2 * D ^ 2 =
          a * g' * (D / G) - a * δ' - b * g' * (D / G) ^ 2 := by
        field_simp
      have habs : |(a * ((g' * D - G * δ') / D ^ 2) * G - b * g') / G ^ 2| * D ^ 2 =
          |a * g' * (D / G) - a * δ' - b * g' * (D / G) ^ 2| := by
        rw [← key, abs_mul, abs_of_nonneg (sq_nonneg D)]
      rw [habs]
      have hA : |a| ≤ C₁ := hC1 _
      have hB : |b| ≤ C := hC _
      have t1 : |a * g' * (D / G)| ≤ C₁ * |g'| := by
        rw [abs_mul, abs_mul]
        calc |a| * |g'| * |D / G| ≤ C₁ * |g'| * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hA (abs_nonneg _)) hr1 hr0
                (mul_nonneg C10 (abs_nonneg _))
          _ = C₁ * |g'| := mul_one _
      have t2 : |a * δ'| ≤ C₁ * |δ'| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hA (abs_nonneg _)
      have t3 : |b * g' * (D / G) ^ 2| ≤ C * |g'| := by
        rw [abs_mul, abs_mul, abs_pow]
        have hp : |D / G| ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1
        calc |b| * |g'| * |D / G| ^ 2 ≤ C * |g'| * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hB (abs_nonneg _)) hp (sq_nonneg _)
                (mul_nonneg C0 (abs_nonneg _))
          _ = C * |g'| := mul_one _
      calc |a * g' * (D / G) - a * δ' - b * g' * (D / G) ^ 2|
          ≤ |a * g' * (D / G) - a * δ'| + |b * g' * (D / G) ^ 2| := abs_sub _ _
        _ ≤ |a * g' * (D / G)| + |a * δ'| + |b * g' * (D / G) ^ 2| :=
          add_le_add (abs_sub _ _) le_rfl
        _ ≤ C₁ * |g'| + C₁ * |δ'| + C * |g'| := by linarith

/-- **`|∂ₓ f_δ(x)| ≤ (C₁ + C)/δ²`** for a fixed window `δ > 0`. -/
theorem abs_deriv_fδ_le {C C₁ δ : ℝ} (hC : ∀ t, |χ.χ t| ≤ C) (hC1 : ∀ t, |deriv χ.χ t| ≤ C₁)
    (hδ : 0 < δ) (x : ℝ) : |deriv (χ.fδ δ) x| ≤ (C₁ + C) / δ ^ 2 := by
  obtain ⟨F', hF, hb⟩ := hasDerivAt_fδ_comp χ hC hC1 (δ := fun _ => δ) (g := fun u => u)
    (hasDerivAt_const x δ) (hasDerivAt_id x) hδ
  have e : (fun u => χ.fδ ((fun _ => δ) u) ((fun u => u) u)) = χ.fδ δ := rfl
  rw [e] at hF
  rw [hF.deriv, le_div_iff₀ (by positivity)]
  simpa using hb

/-! ## 3. Explicit constants of any cutoff -/

/-- `C⁰_χ = max (sup_{[-2,2]} |χ|) 1`. -/
def c0 : ℝ := max (sSup ((fun t => |χ.χ t|) '' Icc (-2) 2)) 1

/-- `C¹_χ = sup_{[-2,2]} |χ'|`. -/
def c1 : ℝ := sSup ((fun t => |deriv χ.χ t|) '' Icc (-2) 2)

theorem two_lt_abs_of_not_mem {t : ℝ} (ht : t ∉ Icc (-2 : ℝ) 2) : 2 < |t| := by
  simp only [mem_Icc, not_and_or, not_le] at ht
  rcases ht with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; exact h

theorem bdd_c1 : BddAbove ((fun t => |deriv χ.χ t|) '' Icc (-2) 2) :=
  isCompact_Icc.bddAbove_image (continuous_deriv χ).abs.continuousOn

theorem c1_nonneg : 0 ≤ c1 χ :=
  (abs_nonneg _).trans (le_csSup (bdd_c1 χ) (mem_image_of_mem _ (by norm_num : (0 : ℝ) ∈ Icc (-2) 2)))

/-- `|χ| ≤ C⁰_χ` on `ℝ`. -/
theorem abs_le_c0 (t : ℝ) : |χ.χ t| ≤ c0 χ := by
  by_cases ht : t ∈ Icc (-2 : ℝ) 2
  · have hbdd : BddAbove ((fun t => |χ.χ t|) '' Icc (-2) 2) :=
      isCompact_Icc.bddAbove_image (χ.smooth.continuous.abs.continuousOn)
    exact (le_csSup hbdd (mem_image_of_mem _ ht)).trans (le_max_left _ _)
  · rw [χ.one t (two_lt_abs_of_not_mem ht).le, abs_one]
    exact le_max_right _ _

/-- `|χ'| ≤ C¹_χ` on `ℝ`. -/
theorem abs_deriv_le_c1 (t : ℝ) : |deriv χ.χ t| ≤ c1 χ := by
  by_cases ht : t ∈ Icc (-2 : ℝ) 2
  · exact le_csSup (bdd_c1 χ) (mem_image_of_mem _ ht)
  · rw [deriv_eq_zero_of_two_lt χ (two_lt_abs_of_not_mem ht), abs_zero]
    exact c1_nonneg χ

/-- **`|∂ₓ f_δ(x)| ≤ C_χ/δ²` with the explicit `C_χ = C¹_χ + C⁰_χ`.** -/
theorem abs_deriv_fδ_le_c {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |deriv (χ.fδ δ) x| ≤ (c1 χ + c0 χ) / δ ^ 2 :=
  abs_deriv_fδ_le χ (abs_le_c0 χ) (abs_deriv_le_c1 χ) hδ x

end General

/-! ## 4. The cutoff of the actual family: `χ(t) = smoothTransition(t² − 1)` -/

section Witness

theorem witness_abs_le (t : ℝ) : |Cutoff.witness.χ t| ≤ 1 := by
  show |Real.smoothTransition (t ^ 2 - 1)| ≤ 1
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem hasDerivAt_glue (x : ℝ) :
    HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) x
  simp only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, sub_zero, mul_one,
    Polynomial.eval_pow, Polynomial.eval_X] at h
  exact h

/-- The derivative of `smoothTransition`: `E(x)E(1−x)(x⁻² + (1−x)⁻²)/(E(x) + E(1−x))²`. -/
def stD (x : ℝ) : ℝ :=
  expNegInvGlue x * expNegInvGlue (1 - x) * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) /
    (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2

theorem hasDerivAt_st (x : ℝ) : HasDerivAt Real.smoothTransition (stD x) x := by
  have ha := hasDerivAt_glue x
  have hb : HasDerivAt (fun y => expNegInvGlue (1 - y))
      (-((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x))) x := by
    have h1 := (hasDerivAt_glue (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
    have e2 : (1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) * -1 =
        -((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x)) := by ring
    rw [e2] at h1
    exact h1
  have hden := ha.add hb
  have hq := ha.fun_div hden (Real.smoothTransition.pos_denom x).ne'
  have e : Real.smoothTransition =
      fun y => expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)) := rfl
  rw [e]
  convert hq using 1
  unfold stD
  simp only [Pi.add_apply]
  ring

theorem sq_mul_exp_neg_le {y : ℝ} (hy : 0 ≤ y) : y ^ 2 * Real.exp (-y) ≤ 4 * Real.exp (-2) := by
  have h1 : y / 2 ≤ Real.exp (y / 2 - 1) := by linarith [Real.add_one_le_exp (y / 2 - 1)]
  have h2 : (y / 2) ^ 2 ≤ Real.exp (y / 2 - 1) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h3 : Real.exp (y / 2 - 1) ^ 2 = Real.exp (y - 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (y - 2) * Real.exp (-y) = Real.exp (-2) := by
    rw [← Real.exp_add]; congr 1; ring
  have he : 0 < Real.exp (-y) := Real.exp_pos _
  have h5 : (y / 2) ^ 2 * Real.exp (-y) ≤ Real.exp (-2) := by
    rw [← h4, ← h3]; exact mul_le_mul_of_nonneg_right h2 he.le
  linarith

theorem st_core {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) :
    Real.exp (-x⁻¹) * Real.exp (-(1 - x)⁻¹) * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) /
      (Real.exp (-x⁻¹) + Real.exp (-(1 - x)⁻¹)) ^ 2 ≤ 8 := by
  set a := Real.exp (-x⁻¹) with ha_def
  set b := Real.exp (-(1 - x)⁻¹) with hb_def
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hx1 : 0 < 1 - x := by linarith
  have hxi : 0 < x⁻¹ := inv_pos.2 h0
  have hinv : (1 - x)⁻¹ ≤ x⁻¹ := inv_anti₀ h0 (by linarith)
  have hinv2 : (1 - x)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hx1 (by norm_num)]; linarith
  have hS : x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2 ≤ 2 * x⁻¹ ^ 2 := by
    have := pow_le_pow_left₀ (inv_pos.2 hx1).le hinv 2
    linarith
  have hS0 : 0 ≤ x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2 := by positivity
  have hbinv : b⁻¹ ≤ Real.exp 2 := by
    rw [hb_def, ← Real.exp_neg, neg_neg]
    exact Real.exp_le_exp.2 hinv2
  have hden : b ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ hb.le (le_add_of_nonneg_left ha.le) 2
  have step1 : a * b * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) / (a + b) ^ 2 ≤
      a * b * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) / b ^ 2 :=
    div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg ha.le hb.le) hS0) (pow_pos hb 2) hden
  have step2 : a * b * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) / b ^ 2 =
      a * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) * b⁻¹ := by
    field_simp
  have step3 : a * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) * b⁻¹ ≤ a * (2 * x⁻¹ ^ 2) * Real.exp 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hS ha.le) hbinv (inv_nonneg.2 hb.le)
      (mul_nonneg ha.le (mul_nonneg zero_le_two (sq_nonneg _)))
  have hy := sq_mul_exp_neg_le hxi.le
  have hee : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
  have step4 : a * (2 * x⁻¹ ^ 2) * Real.exp 2 ≤ 8 := by
    have : a * (2 * x⁻¹ ^ 2) * Real.exp 2 = 2 * Real.exp 2 * (x⁻¹ ^ 2 * Real.exp (-x⁻¹)) := by
      rw [ha_def]; ring
    rw [this]
    have he2 : 0 < Real.exp 2 := Real.exp_pos _
    calc 2 * Real.exp 2 * (x⁻¹ ^ 2 * Real.exp (-x⁻¹)) ≤ 2 * Real.exp 2 * (4 * Real.exp (-2)) :=
          mul_le_mul_of_nonneg_left hy (mul_nonneg zero_le_two he2.le)
      _ = 8 := by linear_combination 8 * hee
  linarith

theorem stD_nonneg (x : ℝ) : 0 ≤ stD x := by
  unfold stD
  exact div_nonneg (mul_nonneg (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))
    (by positivity)) (sq_nonneg _)

/-- **`|smoothTransition'| ≤ 8`.** -/
theorem stD_le (x : ℝ) : stD x ≤ 8 := by
  rcases le_or_gt x 0 with h | h
  · unfold stD; rw [expNegInvGlue.zero_of_nonpos h]; norm_num
  rcases le_or_gt 1 x with h' | h'
  · unfold stD; rw [expNegInvGlue.zero_of_nonpos (by linarith : 1 - x ≤ 0)]; norm_num
  have ex : expNegInvGlue x = Real.exp (-x⁻¹) := by simp [expNegInvGlue, not_le.2 h]
  have ex' : expNegInvGlue (1 - x) = Real.exp (-(1 - x)⁻¹) := by
    simp [expNegInvGlue, not_le.2 (sub_pos.2 h')]
  unfold stD
  rw [ex, ex']
  rcases le_or_gt x (1 / 2) with h2 | h2
  · exact st_core h h2
  · have hc := st_core (x := 1 - x) (by linarith) (by linarith)
    rw [sub_sub_cancel] at hc
    calc Real.exp (-x⁻¹) * Real.exp (-(1 - x)⁻¹) * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) /
          (Real.exp (-x⁻¹) + Real.exp (-(1 - x)⁻¹)) ^ 2
        = Real.exp (-(1 - x)⁻¹) * Real.exp (-x⁻¹) * ((1 - x)⁻¹ ^ 2 + x⁻¹ ^ 2) /
          (Real.exp (-(1 - x)⁻¹) + Real.exp (-x⁻¹)) ^ 2 := by ring
      _ ≤ 8 := hc

theorem st_abs_deriv_le (x : ℝ) : |deriv Real.smoothTransition x| ≤ 8 := by
  rw [(hasDerivAt_st x).deriv, abs_of_nonneg (stD_nonneg x)]
  exact stD_le x

theorem hasDerivAt_witness (t : ℝ) :
    HasDerivAt Cutoff.witness.χ (stD (t ^ 2 - 1) * (2 * t)) t := by
  have h := (hasDerivAt_st (t ^ 2 - 1)).comp t ((hasDerivAt_pow 2 t).sub_const 1)
  have e2 : stD (t ^ 2 - 1) * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) = stD (t ^ 2 - 1) * (2 * t) := by
    norm_num
  rw [e2] at h
  exact h

/-- **`|χ'| ≤ 24` for the cutoff of the actual family.** -/
theorem witness_abs_deriv_le (t : ℝ) : |deriv Cutoff.witness.χ t| ≤ 24 := by
  rw [(hasDerivAt_witness t).deriv, abs_mul, abs_of_nonneg (stD_nonneg _)]
  by_cases ht : t ^ 2 < 2
  · have hat : |2 * t| ≤ 3 := by
      rw [abs_mul, abs_two]
      have h1 : |t| ^ 2 < (3 / 2) ^ 2 := by rw [sq_abs]; linarith
      have h2 : |t| < 3 / 2 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) h1
      linarith
    calc stD (t ^ 2 - 1) * |2 * t| ≤ 8 * 3 :=
          mul_le_mul (stD_le _) hat (abs_nonneg _) (by norm_num)
      _ = 24 := by norm_num
  · push Not at ht
    have h0 : stD (t ^ 2 - 1) = 0 := by
      unfold stD
      rw [expNegInvGlue.zero_of_nonpos (by linarith : 1 - (t ^ 2 - 1) ≤ 0)]
      simp
    rw [h0, zero_mul]
    norm_num

end Witness

end QUJetCalc
