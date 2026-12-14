import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# I1P3Aux: the scalar calculus of the prefix inverse and of the switch, and the product rule for brackets

Source: `imbrie/i1_bounds.md` (IB) 5.1, the proof of **(P3-der′)** (l.703–726 at the tip `a929821`), which
is `imbrie/prefix_written_out.md` (BT) §7 extended to the pending constructors. This file has the three
analytic steps of that proof that are not the induction itself; `imbrie/I1P3.lean` has the induction.

* `Cutoff`: the cutoff of `rule_spec.md` (RS) 1.1 step 1 and BT §2: `χ` differentiable, `0` on `[−1, 1]`,
  `1` outside `(−2, 2)`, `0 ≤ χ ≤ 1` (so `c_0 = c_1 = 1`, `‖χ‖_∞ = 1`), `|χ′| ≤ X1` (`X1` stands for `‖χ′‖_∞`).
  Evenness and smoothness beyond `C¹` are not used. `exists_cutoff`: such a cutoff exists
  (`χ(u) = smoothTransition((u² − 1)/3)`), so no statement below is empty.
* `Cutoff.finv`: `f_δ(u) = χ(u/δ)/u` (BT §2; `0` at `u = 0` by Lean's `x/0 = 0`).
  `abs_finv_le`: `|f_δ(u)| ≤ 1/δ` (BT §2, `|f_δ| ≤ c_0/δ`).
* `hasDerivAt_finv`, `abs_dfinv_le` (IB 5.1 l.707–710, BT §7 "Inverse"): for real functions `F` (an entry
  `F⁰_S(σ)` of the bare energy difference) and `δ` (the threshold `δ_I`) of one coordinate,
  `∂[f_δ(F)] = χ′(F/δ)(∂F/δ − F∂δ/δ²)/F − χ(F/δ)∂F/F²`, and `|∂[f_δ(F)]| ≤ (4X1 + 2)/δ²` when `|∂F| ≤ 2`,
  `|∂δ| ≤ 1`, `δ > 0`. Hypotheses supplied by the paper: fact (t) of IB 5.1 (`|∂_xF⁰_S| ≤ 2`,
  `|∂_xδ_I| ≤ ε^{κ_pre} ≤ 1`). At a zero of `F` the function is locally zero; this case is proved, not assumed.
* `hasDerivAt_switch`, `abs_dswitch_le` (IB 5.1 l.720–722, the residual (π2)):
  `∂[χ(F/δ)] = χ′(F/δ)(∂F/δ − F∂δ/δ²)`, of modulus `≤ 4X1/δ`.
* `norm_bracket_le`, `hasDerivAt_bracket`, `bracket_step` (IB 5.1 l.715–718, BT §7 "Word"; IB 5.3 item 5):
  `‖[a, c]‖ ≤ 2‖a‖‖c‖`, the Leibniz rule for a commutator in a normed algebra, and the step
  "`d K N` is preserved: counts add, majorants multiply".
* `hasDerivAt_diag`, `mul_step`: a left multiplication by a "diagonal operator" `diag (g(F⁰_S(σ)))_σ`
  (sector form, fact (s) of IB 5.1), `diag` any continuous linear map from functions on the configurations.
* `Par`: the parameters of the prefix (`χ`, `γ`, `0 < ε ≤ 1`, `0 ≤ κ_pre ≤ 1`, `0 < τ_0 ≤ 1`) and the derived
  constants `e = ε^{κ_pre}`, `C_K = 4‖χ′‖_∞ + 2`, `δ_* = τ_0 e`, `K = C_K/δ_*`, `b = γ/e`,
  `K_pre = (2C_K/τ_0)ε^{1−κ_pre}`, `M = αΓ^w` (`Γ = γ/ε`), with their arithmetic.
* `shell_arith`: the real arithmetic of IB 5.3 item 3 (from (S3) to `11 C_χ δ^{−4} … (n+d) K′`), stated
  with abstract majorants; `imbrie/I1Ser.lean` instantiates it.
-/

set_option autoImplicit false

namespace I1P3Aux

open Topology

/-- The cutoff `χ` of RS 1.1 step 1 with its derivative and a bound `X1` for `‖χ′‖_∞`. -/
structure Cutoff where
  /-- the cutoff -/
  χ : ℝ → ℝ
  /-- its derivative -/
  χ' : ℝ → ℝ
  /-- a bound for `‖χ′‖_∞` -/
  X1 : ℝ
  hasDeriv : ∀ u, HasDerivAt χ (χ' u) u
  zero_of_abs_le : ∀ u, |u| ≤ 1 → χ u = 0
  one_of_le_abs : ∀ u, 2 ≤ |u| → χ u = 1
  nonneg : ∀ u, 0 ≤ χ u
  le_one : ∀ u, χ u ≤ 1
  abs_deriv_le : ∀ u, |χ' u| ≤ X1

lemma abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [sub_eq_add_neg]
  exact (abs_add_le a (-b)).trans_eq (by rw [abs_neg])

namespace Cutoff

variable (c : Cutoff)

lemma X1_nonneg : 0 ≤ c.X1 := (abs_nonneg _).trans (c.abs_deriv_le 0)

lemma deriv_eq_zero_of_abs_lt {u : ℝ} (hu : |u| < 1) : c.χ' u = 0 := by
  have hev : c.χ =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hu] with v hv
      using c.zero_of_abs_le v (le_of_lt hv)
  exact (c.hasDeriv u).unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev)

lemma deriv_eq_zero_of_lt_abs {u : ℝ} (hu : 2 < |u|) : c.χ' u = 0 := by
  have hev : c.χ =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hu] with v hv
      using c.one_of_le_abs v (le_of_lt hv)
  exact (c.hasDeriv u).unique ((hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev)

/-- On the support of `χ′`, `1 ≤ |u| ≤ 2`. -/
lemma abs_mem_of_deriv_ne {u : ℝ} (h : c.χ' u ≠ 0) : 1 ≤ |u| ∧ |u| ≤ 2 := by
  constructor
  · by_contra hlt
    exact h (c.deriv_eq_zero_of_abs_lt (not_le.1 hlt))
  · by_contra hlt
    exact h (c.deriv_eq_zero_of_lt_abs (not_le.1 hlt))

/-- On the support of `χ`, `|u| > 1`. -/
lemma one_lt_abs_of_ne {u : ℝ} (h : c.χ u ≠ 0) : 1 < |u| := by
  by_contra hle
  exact h (c.zero_of_abs_le u (not_lt.1 hle))

/-- `f_δ(u) = χ(u/δ)/u`. -/
noncomputable def finv (δ u : ℝ) : ℝ := c.χ (u / δ) / u

/-- `|f_δ| ≤ 1/δ` (`c_0 = 1`). -/
theorem abs_finv_le {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : |c.finv δ u| ≤ 1 / δ := by
  unfold finv
  by_cases h : c.χ (u / δ) = 0
  · rw [h, zero_div, abs_zero]
    positivity
  · have h1 := c.one_lt_abs_of_ne h
    rw [abs_div, abs_of_pos hδ, lt_div_iff₀ hδ, one_mul] at h1
    have hu : 0 < |u| := hδ.trans h1
    rw [abs_div, abs_of_nonneg (c.nonneg _), div_le_div_iff₀ hu hδ]
    exact mul_le_mul (c.le_one _) h1.le hδ.le zero_le_one

/-- The derivative of the switch `χ(F/δ)` along one coordinate. -/
theorem hasDerivAt_switch {F δ : ℝ → ℝ} {F' δ' x₀ : ℝ} (hF : HasDerivAt F F' x₀)
    (hδ : HasDerivAt δ δ' x₀) (hδ0 : δ x₀ ≠ 0) :
    HasDerivAt (fun x => c.χ (F x / δ x))
      (c.χ' (F x₀ / δ x₀) * (F' / δ x₀ - F x₀ * δ' / δ x₀ ^ 2)) x₀ := by
  have hq : HasDerivAt (fun x => F x / δ x) ((F' * δ x₀ - F x₀ * δ') / δ x₀ ^ 2) x₀ :=
    hF.fun_div hδ hδ0
  have hq' : (F' * δ x₀ - F x₀ * δ') / δ x₀ ^ 2 = F' / δ x₀ - F x₀ * δ' / δ x₀ ^ 2 := by
    field_simp
  rw [hq'] at hq
  exact (c.hasDeriv _).comp x₀ hq

/-- `|χ′(F/δ)(∂F/δ − F∂δ/δ²)| ≤ 4‖χ′‖_∞/δ` (on the support of `χ′`, `|F| ≤ 2δ`). -/
theorem abs_dswitch_le {Fv δv F' δ' : ℝ} (hδ : 0 < δv) (hF' : |F'| ≤ 2) (hδ' : |δ'| ≤ 1) :
    |c.χ' (Fv / δv) * (F' / δv - Fv * δ' / δv ^ 2)| ≤ 4 * c.X1 / δv := by
  have hX := c.X1_nonneg
  by_cases h : c.χ' (Fv / δv) = 0
  · rw [h, zero_mul, abs_zero]
    positivity
  · have h2 := (c.abs_mem_of_deriv_ne h).2
    rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ] at h2
    have e1 : |F' / δv - Fv * δ' / δv ^ 2| ≤ 4 / δv := by
      have a1 : |F' / δv| ≤ 2 / δv := by
        rw [abs_div, abs_of_pos hδ]
        exact div_le_div_of_nonneg_right hF' hδ.le
      have a2 : |Fv * δ' / δv ^ 2| ≤ 2 / δv := by
        rw [abs_div, abs_mul, abs_of_pos (pow_pos hδ 2), div_le_div_iff₀ (pow_pos hδ 2) hδ]
        have h3 : |Fv| * |δ'| ≤ 2 * δv * 1 := mul_le_mul h2 hδ' (abs_nonneg _) (by positivity)
        exact (mul_le_mul_of_nonneg_right h3 hδ.le).trans_eq (by ring)
      calc |F' / δv - Fv * δ' / δv ^ 2| ≤ |F' / δv| + |Fv * δ' / δv ^ 2| := abs_sub_le_add _ _
        _ ≤ 2 / δv + 2 / δv := add_le_add a1 a2
        _ = 4 / δv := by ring
    rw [abs_mul]
    calc |c.χ' (Fv / δv)| * |F' / δv - Fv * δ' / δv ^ 2| ≤ c.X1 * (4 / δv) :=
          mul_le_mul (c.abs_deriv_le _) e1 (abs_nonneg _) hX
      _ = 4 * c.X1 / δv := by ring

/-- The value of `∂[f_δ(F)]`: `χ′(F/δ)(∂F/δ − F∂δ/δ²)/F − χ(F/δ)∂F/F²`. -/
noncomputable def dfinv (Fv δv F' δ' : ℝ) : ℝ :=
  c.χ' (Fv / δv) * (F' / δv - Fv * δ' / δv ^ 2) / Fv - c.χ (Fv / δv) * F' / Fv ^ 2

/-- The derivative of `f_δ(F)` along one coordinate, `δ > 0`; no condition on `F`. -/
theorem hasDerivAt_finv {F δ : ℝ → ℝ} {F' δ' x₀ : ℝ} (hF : HasDerivAt F F' x₀)
    (hδ : HasDerivAt δ δ' x₀) (hδ0 : 0 < δ x₀) :
    HasDerivAt (fun x => c.finv (δ x) (F x)) (c.dfinv (F x₀) (δ x₀) F' δ') x₀ := by
  by_cases hF0 : F x₀ = 0
  · have hcont : ContinuousAt (fun x => F x / δ x) x₀ :=
      hF.continuousAt.div hδ.continuousAt hδ0.ne'
    have h1 : {y : ℝ | |y| < 1} ∈ 𝓝 (F x₀ / δ x₀) := by
      apply (isOpen_lt continuous_abs continuous_const).mem_nhds
      show |F x₀ / δ x₀| < 1
      rw [hF0, zero_div, abs_zero]
      exact one_pos
    have hz : (fun x => c.finv (δ x) (F x)) =ᶠ[𝓝 x₀] fun _ => (0 : ℝ) := by
      filter_upwards [hcont.preimage_mem_nhds h1] with x hx
      have hx' : |F x / δ x| < 1 := hx
      simp only [finv, c.zero_of_abs_le _ hx'.le, zero_div]
    have hval : c.dfinv (F x₀) (δ x₀) F' δ' = 0 := by
      simp [dfinv, hF0]
    rw [hval]
    exact (hasDerivAt_const x₀ (0 : ℝ)).congr_of_eventuallyEq hz
  · have hsw := c.hasDerivAt_switch hF hδ hδ0.ne'
    have h : HasDerivAt (fun x => c.finv (δ x) (F x)) _ x₀ := hsw.fun_div hF hF0
    refine h.congr_deriv ?_
    unfold dfinv
    field_simp

/-- `|∂[f_δ(F)]| ≤ C′/δ²`, `C′ = 4‖χ′‖_∞ + 2‖χ‖_∞` (on the support of `χ′`, `δ ≤ |F| ≤ 2δ`; on the support
of `χ`, `|F| ≥ δ`). -/
theorem abs_dfinv_le {Fv δv F' δ' : ℝ} (hδ : 0 < δv) (hF' : |F'| ≤ 2) (hδ' : |δ'| ≤ 1) :
    |c.dfinv Fv δv F' δ'| ≤ (4 * c.X1 + 2) / δv ^ 2 := by
  unfold dfinv
  have hX := c.X1_nonneg
  have t1 : |c.χ' (Fv / δv) * (F' / δv - Fv * δ' / δv ^ 2) / Fv| ≤ 4 * c.X1 / δv ^ 2 := by
    by_cases h : c.χ' (Fv / δv) = 0
    · rw [h, zero_mul, zero_div, abs_zero]
      positivity
    · have h1 := (c.abs_mem_of_deriv_ne h).1
      rw [abs_div, abs_of_pos hδ, le_div_iff₀ hδ, one_mul] at h1
      have hFpos : 0 < |Fv| := hδ.trans_le h1
      rw [abs_div, div_le_div_iff₀ hFpos (pow_pos hδ 2)]
      have hsw := c.abs_dswitch_le (Fv := Fv) hδ hF' hδ'
      calc |c.χ' (Fv / δv) * (F' / δv - Fv * δ' / δv ^ 2)| * δv ^ 2
          ≤ 4 * c.X1 / δv * δv ^ 2 := mul_le_mul_of_nonneg_right hsw (by positivity)
        _ = 4 * c.X1 * δv := by field_simp
        _ ≤ 4 * c.X1 * |Fv| := mul_le_mul_of_nonneg_left h1 (by positivity)
  have t2 : |c.χ (Fv / δv) * F' / Fv ^ 2| ≤ 2 / δv ^ 2 := by
    by_cases h : c.χ (Fv / δv) = 0
    · rw [h, zero_mul, zero_div, abs_zero]
      positivity
    · have h1 := c.one_lt_abs_of_ne h
      rw [abs_div, abs_of_pos hδ, lt_div_iff₀ hδ, one_mul] at h1
      have hFpos : 0 < |Fv| := hδ.trans h1
      have hF0 : Fv ≠ 0 := abs_pos.1 hFpos
      have hsq : δv ^ 2 ≤ Fv ^ 2 := by
        rw [← sq_abs Fv]
        exact pow_le_pow_left₀ hδ.le h1.le 2
      have hnum : |c.χ (Fv / δv) * F'| ≤ 2 := by
        rw [abs_mul, abs_of_nonneg (c.nonneg _)]
        calc c.χ (Fv / δv) * |F'| ≤ 1 * 2 := mul_le_mul (c.le_one _) hF' (abs_nonneg _) zero_le_one
          _ = 2 := one_mul 2
      rw [abs_div, abs_of_pos (by positivity : 0 < Fv ^ 2)]
      exact div_le_div₀ (by norm_num) hnum (pow_pos hδ 2) hsq
  calc |c.χ' (Fv / δv) * (F' / δv - Fv * δ' / δv ^ 2) / Fv - c.χ (Fv / δv) * F' / Fv ^ 2|
      ≤ |c.χ' (Fv / δv) * (F' / δv - Fv * δ' / δv ^ 2) / Fv| + |c.χ (Fv / δv) * F' / Fv ^ 2| :=
        abs_sub_le_add _ _
    _ ≤ 4 * c.X1 / δv ^ 2 + 2 / δv ^ 2 := add_le_add t1 t2
    _ = (4 * c.X1 + 2) / δv ^ 2 := by ring

end Cutoff

/-! ### A cutoff exists -/

/-- `χ(u) = smoothTransition((u² − 1)/3)`: smooth, even, `0` on `[−1, 1]`, `1` outside `(−2, 2)`. -/
noncomputable def stdχ (u : ℝ) : ℝ := Real.smoothTransition ((u ^ 2 - 1) / 3)

lemma stdχ_contDiff : ContDiff ℝ 1 stdχ :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const 3)

theorem exists_cutoff : ∃ c : Cutoff, c.χ = stdχ := by
  have hdiff : Differentiable ℝ stdχ := stdχ_contDiff.differentiable one_ne_zero
  have hcont : Continuous (deriv stdχ) := stdχ_contDiff.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Set.Icc (-2 : ℝ) 2))
  have h0 : ∀ u : ℝ, |u| ≤ 1 → stdχ u = 0 := by
    intro u hu
    apply Real.smoothTransition.zero_of_nonpos
    have : u ^ 2 ≤ 1 := by
      rw [← sq_abs u]
      exact pow_le_one₀ (abs_nonneg u) hu
    linarith
  have h1 : ∀ u : ℝ, 2 ≤ |u| → stdχ u = 1 := by
    intro u hu
    apply Real.smoothTransition.one_of_one_le
    have : (2 : ℝ) ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs u]
      exact pow_le_pow_left₀ (by norm_num) hu 2
    linarith
  refine ⟨⟨stdχ, deriv stdχ, max C 0, fun u => (hdiff u).hasDerivAt, h0, h1,
    fun u => Real.smoothTransition.nonneg _, fun u => Real.smoothTransition.le_one _, ?_⟩, rfl⟩
  intro u
  by_cases hu : |u| ≤ 2
  · have := hC u (abs_le.1 hu)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have hev : stdχ =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (not_le.1 hu)] with v hv
        using h1 v (le_of_lt hv)
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _

/-! ### Brackets and diagonal multipliers in a normed algebra -/

section Algebra

variable {𝔸 : Type*} [NormedRing 𝔸]

/-- `‖[a, c]‖ ≤ 2‖a‖‖c‖`. -/
lemma norm_bracket_le (a c : 𝔸) : ‖a * c - c * a‖ ≤ 2 * ‖a‖ * ‖c‖ := by
  calc ‖a * c - c * a‖ ≤ ‖a * c‖ + ‖c * a‖ := norm_sub_le _ _
    _ ≤ ‖a‖ * ‖c‖ + ‖c‖ * ‖a‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖a‖ * ‖c‖ := by ring

lemma norm_dbracket_le (a a' c c' : 𝔸) :
    ‖a' * c + a * c' - (c' * a + c * a')‖ ≤ 2 * ‖a'‖ * ‖c‖ + 2 * ‖a‖ * ‖c'‖ := by
  have h : a' * c + a * c' - (c' * a + c * a') = (a' * c - c * a') + (a * c' - c' * a) := by abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_bracket_le a' c) (norm_bracket_le a c'))

/-- The word step: if `‖a‖ ≤ N_a`, `‖∂a‖ ≤ d_a K N_a`, `‖c‖ ≤ N_c`, `‖∂c‖ ≤ d_c K N_c`, then
`‖[a, c]‖ ≤ 2N_aN_c` and `‖∂[a, c]‖ ≤ (d_a + d_c) K (2N_aN_c)`: counts add, majorants multiply. -/
theorem bracket_step {a a' c c' : 𝔸} {Na Nc K da dc : ℝ} (hNa : 0 ≤ Na) (hK : 0 ≤ K)
    (hda : 0 ≤ da)
    (ha : ‖a‖ ≤ Na) (ha' : ‖a'‖ ≤ da * K * Na) (hc : ‖c‖ ≤ Nc) (hc' : ‖c'‖ ≤ dc * K * Nc) :
    ‖a * c - c * a‖ ≤ 2 * Na * Nc ∧
      ‖a' * c + a * c' - (c' * a + c * a')‖ ≤ (da + dc) * K * (2 * Na * Nc) := by
  constructor
  · calc ‖a * c - c * a‖ ≤ 2 * ‖a‖ * ‖c‖ := norm_bracket_le a c
      _ ≤ 2 * Na * Nc :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hc (norm_nonneg _) (by positivity)
  · have h1 : 2 * ‖a'‖ * ‖c‖ ≤ 2 * (da * K * Na) * Nc :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha' (by norm_num)) hc (norm_nonneg _) (by positivity)
    have h2 : 2 * ‖a‖ * ‖c'‖ ≤ 2 * Na * (dc * K * Nc) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hc' (norm_nonneg _) (by positivity)
    calc ‖a' * c + a * c' - (c' * a + c * a')‖ ≤ 2 * ‖a'‖ * ‖c‖ + 2 * ‖a‖ * ‖c'‖ :=
          norm_dbracket_le a a' c c'
      _ ≤ 2 * (da * K * Na) * Nc + 2 * Na * (dc * K * Nc) := add_le_add h1 h2
      _ = (da + dc) * K * (2 * Na * Nc) := by ring

/-- The multiplier step: `‖m c‖ ≤ μ₀N` and `‖∂(m c)‖ ≤ μ₁N + μ₀ d K N`. -/
theorem mul_step {m m' c c' : 𝔸} {μ0 μ1 N D : ℝ} (hμ0 : 0 ≤ μ0)
    (hm : ‖m‖ ≤ μ0) (hm' : ‖m'‖ ≤ μ1) (hc : ‖c‖ ≤ N) (hc' : ‖c'‖ ≤ D) :
    ‖m * c‖ ≤ μ0 * N ∧ ‖m' * c + m * c'‖ ≤ μ1 * N + μ0 * D := by
  have hμ1 : 0 ≤ μ1 := (norm_nonneg _).trans hm'
  constructor
  · exact (norm_mul_le _ _).trans (mul_le_mul hm hc (norm_nonneg _) hμ0)
  · calc ‖m' * c + m * c'‖ ≤ ‖m' * c‖ + ‖m * c'‖ := norm_add_le _ _
      _ ≤ ‖m'‖ * ‖c‖ + ‖m‖ * ‖c'‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ μ1 * N + μ0 * D :=
        add_le_add (mul_le_mul hm' hc (norm_nonneg _) hμ1) (mul_le_mul hm hc' (norm_nonneg _) hμ0)

variable [NormedAlgebra ℝ 𝔸]

/-- The Leibniz rule for a commutator. -/
theorem hasDerivAt_bracket {a c : ℝ → 𝔸} {a' c' : 𝔸} {x₀ : ℝ} (ha : HasDerivAt a a' x₀)
    (hc : HasDerivAt c c' x₀) :
    HasDerivAt (fun x => a x * c x - c x * a x)
      (a' * c x₀ + a x₀ * c' - (c' * a x₀ + c x₀ * a')) x₀ :=
  (ha.fun_mul hc).fun_sub (hc.fun_mul ha)

variable {ι : Type*} [Fintype ι]

/-- A diagonal multiplier `diag (u_σ(x))_σ` is differentiated entrywise. -/
theorem hasDerivAt_diag (diag : (ι → ℝ) →L[ℝ] 𝔸) {u : ι → ℝ → ℝ} {u' : ι → ℝ} {x₀ : ℝ}
    (hu : ∀ σ, HasDerivAt (u σ) (u' σ) x₀) :
    HasDerivAt (fun x => diag (fun σ => u σ x)) (diag u') x₀ :=
  diag.hasFDerivAt.comp_hasDerivAt x₀
    ((hasDerivAt_pi (φ := fun x σ => u σ x) (φ' := u')).2 hu)

/-- `‖diag v‖ ≤ sup_σ |v_σ|` for a contraction `diag` (sector form). -/
lemma norm_diag_le {diag : (ι → ℝ) →L[ℝ] 𝔸} (hdiag : ∀ v, ‖diag v‖ ≤ ‖v‖) {v : ι → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hv : ∀ σ, |v σ| ≤ r) : ‖diag v‖ ≤ r :=
  (hdiag v).trans ((pi_norm_le_iff_of_nonneg hr).2 fun σ => by
    rw [Real.norm_eq_abs]
    exact hv σ)

end Algebra

/-! ### The parameters of the prefix and their arithmetic -/

/-- The parameters of the prefix: the cutoff, `γ`, `ε`, `κ = κ_pre`, `τ_0`. -/
structure Par where
  /-- the cutoff `χ` -/
  cut : Cutoff
  /-- `γ` -/
  γ : ℝ
  /-- `ε` -/
  ε : ℝ
  /-- `κ_pre` -/
  κ : ℝ
  /-- `τ_0` -/
  τ0 : ℝ
  γ_nonneg : 0 ≤ γ
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  κ_nonneg : 0 ≤ κ
  κ_le : κ ≤ 1
  τ0_pos : 0 < τ0
  τ0_le : τ0 ≤ 1

namespace Par

variable (P : Par)

/-- `e = ε^{κ_pre}`. -/
noncomputable def e : ℝ := P.ε ^ P.κ

/-- `C_K = 4‖χ′‖_∞ + 2‖χ‖_∞`, `‖χ‖_∞ = 1`. -/
noncomputable def CK : ℝ := 4 * P.cut.X1 + 2

/-- `δ_* = τ_0 ε^{κ_pre}`. -/
noncomputable def δs : ℝ := P.τ0 * P.e

/-- `K = C_K/δ_*`. -/
noncomputable def K : ℝ := P.CK / P.δs

/-- `b = γ ε^{−κ_pre}`. -/
noncomputable def b : ℝ := P.γ / P.e

/-- `K_pre = (2C_K/τ_0) ε^{1−κ_pre}`. -/
noncomputable def Kpre : ℝ := 2 * P.CK / P.τ0 * P.ε ^ (1 - P.κ)

/-- `M = α Γ^w`, `Γ = γ/ε`. -/
noncomputable def M (α : ℝ) (w : ℕ) : ℝ := α * (P.γ / P.ε) ^ w

lemma e_pos : 0 < P.e := Real.rpow_pos_of_pos P.ε_pos _

lemma e_le_one : P.e ≤ 1 := Real.rpow_le_one P.ε_pos.le P.ε_le P.κ_nonneg

lemma two_le_CK : 2 ≤ P.CK := by
  unfold CK
  linarith [P.cut.X1_nonneg]

lemma CK_pos : 0 < P.CK := by linarith [P.two_le_CK]

lemma δs_pos : 0 < P.δs := mul_pos P.τ0_pos P.e_pos

lemma δs_le_one : P.δs ≤ 1 :=
  calc P.τ0 * P.e ≤ 1 * 1 := mul_le_mul P.τ0_le P.e_le_one P.e_pos.le zero_le_one
    _ = 1 := one_mul 1

lemma K_pos : 0 < P.K := div_pos P.CK_pos P.δs_pos

lemma one_le_K : 1 ≤ P.K := by
  unfold K
  rw [le_div_iff₀ P.δs_pos]
  linarith [P.δs_le_one, P.two_le_CK]

lemma b_nonneg : 0 ≤ P.b := div_nonneg P.γ_nonneg P.e_pos.le

lemma b_mul_e : P.b * P.e = P.γ := div_mul_cancel₀ _ P.e_pos.ne'

lemma K_mul_e : P.K * P.e = P.CK / P.τ0 := by
  have h1 := P.e_pos.ne'
  have h2 := P.τ0_pos.ne'
  unfold K δs
  field_simp

/-- At a hard anchor `K |Γ_λ| ≥ C_K ε^{−κ_pre} ≥ 1`. -/
lemma one_le_K_mul {g : ℝ} (hg : P.τ0 ≤ g) : 1 ≤ P.K * g := by
  have h1 : P.K * P.τ0 = P.CK / P.e := by
    have h1 := P.e_pos.ne'
    have h2 := P.τ0_pos.ne'
    unfold K δs
    field_simp
  have h2 : 1 ≤ P.CK / P.e := by
    rw [le_div_iff₀ P.e_pos]
    linarith [P.e_le_one, P.two_le_CK]
  calc 1 ≤ P.K * P.τ0 := h1 ▸ h2
    _ ≤ P.K * g := mul_le_mul_of_nonneg_left hg P.K_pos.le

lemma CK_div_le_K {δ : ℝ} (h : P.δs ≤ δ) : P.CK / δ ≤ P.K :=
  div_le_div_of_nonneg_left P.CK_pos.le P.δs_pos h

lemma four_X1_div_le_K {δ : ℝ} (h : P.δs ≤ δ) : 4 * P.cut.X1 / δ ≤ P.K :=
  (div_le_div_of_nonneg_right (by unfold CK; linarith) (P.δs_pos.trans_le h).le).trans
    (P.CK_div_le_K h)

/-- `ε^{(1−κ)w} = (ε/e)^w`. -/
lemma rpow_one_sub_mul (w : ℕ) : P.ε ^ ((1 - P.κ) * w) = (P.ε / P.e) ^ w := by
  rw [Real.rpow_mul P.ε_pos.le, Real.rpow_natCast, Real.rpow_sub P.ε_pos, Real.rpow_one]
  rfl

/-- `M ε^{(1−κ)w} = α γ^w ε^{−κ w}`. -/
lemma M_mul_rpow (α : ℝ) (w : ℕ) : P.M α w * P.ε ^ ((1 - P.κ) * w) = α * P.b ^ w := by
  have h1 := P.e_pos.ne'
  have h2 := P.ε_pos.ne'
  rw [P.rpow_one_sub_mul, M, mul_assoc, ← mul_pow, b]
  congr 2
  field_simp

lemma M_nonneg {α : ℝ} (hα : 0 ≤ α) (w : ℕ) : 0 ≤ P.M α w :=
  mul_nonneg hα (pow_nonneg (div_nonneg P.γ_nonneg P.ε_pos.le) w)

end Par

/-! ### The arithmetic of the derivative of a shell (used in `I1Ser.shell_step`) -/

/-- The arithmetic of IB 5.3 item 3 with abstract majorants (`D = δ^{−1}`). -/
lemma shell_arith {Cχ D A B1 B2 K' nW dW n1 d1 n2 d2 dE dδ dρ dA N P1 P2 : ℝ} {r : ℕ}
    (hCχ : 0 ≤ Cχ) (hD : 1 ≤ D) (hr : r ≤ 3) (hN : 1 ≤ N) (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2)
    (hK' : 1 ≤ K') (hA : 0 ≤ A) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (hnW0 : 0 ≤ nW) (hnW : nW ≤ 2 * A) (hdW : dW ≤ 3 * A * N * K')
    (hn10 : 0 ≤ n1) (hn1 : n1 ≤ B1) (hd1 : d1 ≤ B1 * P1 * K')
    (hn20 : 0 ≤ n2) (hn2 : n2 ≤ B2) (hd2 : d2 ≤ B2 * P2 * K')
    (hdE : dE ≤ 2) (hdδ : dδ ≤ 1) (hdρ : dρ ≤ K')
    (hS3 : dA ≤ Cχ * D ^ r * (dW * (n1 * n2) + nW * (d1 * n2 + n1 * d2)
      + nW * (n1 * n2) * (D * dE + D * dδ + dρ))) :
    dA ≤ 11 * Cχ * D ^ 4 * (A * B1 * B2) * (N + P1 + P2) * K' := by
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hK0 : 0 ≤ K' := zero_le_one.trans hK'
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hn12 : n1 * n2 ≤ B1 * B2 := mul_le_mul hn1 hn2 hn20 hB1
  have T1 : dW * (n1 * n2) ≤ 3 * A * N * K' * (B1 * B2) :=
    (mul_le_mul_of_nonneg_right hdW (mul_nonneg hn10 hn20)).trans
      (mul_le_mul_of_nonneg_left hn12 (by positivity))
  have hX : d1 * n2 + n1 * d2 ≤ B1 * P1 * K' * B2 + B1 * (B2 * P2 * K') :=
    add_le_add
      ((mul_le_mul_of_nonneg_right hd1 hn20).trans (mul_le_mul_of_nonneg_left hn2 (by positivity)))
      ((mul_le_mul_of_nonneg_left hd2 hn10).trans (mul_le_mul_of_nonneg_right hn1 (by positivity)))
  have T2 : nW * (d1 * n2 + n1 * d2) ≤ 2 * A * (B1 * P1 * K' * B2 + B1 * (B2 * P2 * K')) :=
    (mul_le_mul_of_nonneg_left hX hnW0).trans (mul_le_mul_of_nonneg_right hnW (by positivity))
  have hZ : D * dE + D * dδ + dρ ≤ 3 * D + K' := by
    have := mul_le_mul_of_nonneg_left hdE hD0
    have := mul_le_mul_of_nonneg_left hdδ hD0
    linarith
  have hY : nW * (n1 * n2) ≤ 2 * A * (B1 * B2) :=
    mul_le_mul hnW hn12 (mul_nonneg hn10 hn20) (by positivity)
  have T3 : nW * (n1 * n2) * (D * dE + D * dδ + dρ) ≤ 2 * A * (B1 * B2) * (3 * D + K') :=
    (mul_le_mul_of_nonneg_left hZ (mul_nonneg hnW0 (mul_nonneg hn10 hn20))).trans
      (mul_le_mul_of_nonneg_right hY (by positivity))
  have hQ : 0 ≤ A * B1 * B2 := by positivity
  have hlin : 3 * N * K' + 2 * (P1 + P2) * K' + 2 * (3 * D + K') ≤ 11 * (N + P1 + P2) * K' * D := by
    have f1 : N * K' ≤ N * K' * D := le_mul_of_one_le_right (by positivity) hD
    have f2 : P1 * K' ≤ P1 * K' * D := le_mul_of_one_le_right (by positivity) hD
    have f3 : P2 * K' ≤ P2 * K' * D := le_mul_of_one_le_right (by positivity) hD
    have f4 : D ≤ N * K' * D := le_mul_of_one_le_left hD0 (one_le_mul_of_one_le_of_one_le hN hK')
    have f5 : K' ≤ N * K' := le_mul_of_one_le_left hK0 hN
    have f6 : 0 ≤ P1 * K' * D := by positivity
    have f7 : 0 ≤ P2 * K' * D := by positivity
    have heq : 11 * (N + P1 + P2) * K' * D =
        11 * (N * K' * D) + 11 * (P1 * K' * D) + 11 * (P2 * K' * D) := by ring
    have heq2 : 3 * N * K' + 2 * (P1 + P2) * K' + 2 * (3 * D + K') =
        3 * (N * K') + 2 * (P1 * K') + 2 * (P2 * K') + 6 * D + 2 * K' := by ring
    linarith
  have hsum : dW * (n1 * n2) + nW * (d1 * n2 + n1 * d2)
      + nW * (n1 * n2) * (D * dE + D * dδ + dρ) ≤ A * B1 * B2 * (11 * (N + P1 + P2) * K' * D) := by
    calc dW * (n1 * n2) + nW * (d1 * n2 + n1 * d2) + nW * (n1 * n2) * (D * dE + D * dδ + dρ)
        ≤ 3 * A * N * K' * (B1 * B2) + 2 * A * (B1 * P1 * K' * B2 + B1 * (B2 * P2 * K'))
          + 2 * A * (B1 * B2) * (3 * D + K') := add_le_add (add_le_add T1 T2) T3
      _ = A * B1 * B2 * (3 * N * K' + 2 * (P1 + P2) * K' + 2 * (3 * D + K')) := by ring
      _ ≤ A * B1 * B2 * (11 * (N + P1 + P2) * K' * D) := mul_le_mul_of_nonneg_left hlin hQ
  have hpow : D ^ r * D ≤ D ^ 4 := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hD (by omega)
  calc dA ≤ Cχ * D ^ r * (A * B1 * B2 * (11 * (N + P1 + P2) * K' * D)) :=
        hS3.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = 11 * Cχ * (D ^ r * D) * (A * B1 * B2) * (N + P1 + P2) * K' := by ring
    _ ≤ 11 * Cχ * D ^ 4 * (A * B1 * B2) * (N + P1 + P2) * K' := by
      have h1 : 11 * Cχ * (D ^ r * D) ≤ 11 * Cχ * D ^ 4 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hQ) (by positivity)) hK0

end I1P3Aux
