import imbrie.QPTwoCopySecond
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Explicit quantitative third Fourier moment for the unchanged original cutoff witness.
All analytic and arithmetic lemmas below are new proofs. Existing Cutoff/PZ declarations
are imported from the original project and are not redefined here. -/


/-! New proof module: FourierBudget -/
noncomputable section
open MeasureTheory Complex FourierTransform
open scoped ContDiff ComplexConjugate NNReal ENNReal BigOperators

namespace TwoCopyBudget

/-- Schwartz derivatives are integrable, including the precise real iterated derivative
needed by Mathlib's quantitative Fourier decay theorem. -/
theorem schwartz_iteratedDeriv_integrable (f : SchwartzMap ℝ ℂ) (k : ℕ) :
    Integrable (iteratedDeriv k (f : ℝ → ℂ)) := by
  have hnorm : Integrable (fun x : ℝ => ‖iteratedDeriv k (f : ℝ → ℂ) x‖) := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
      f.integrable_pow_mul_iteratedFDeriv volume 0 k
  exact (integrable_norm_iff ((f.smooth k).continuous_iteratedDeriv' k).aestronglyMeasurable).mp hnorm

/-- Explicit fourth Fourier moment budget in terms of the zeroth and sixth physical
L1 norms. No unidentified Schwartz seminorm constant occurs. -/
theorem fourth_fourier_moment_le (f : SchwartzMap ℝ ℂ) :
    (∫ u : ℝ, |u| ^ 4 * ‖(𝓕 f) u‖) ≤
      2 * Real.pi * ((∫ v : ℝ, ‖f v‖) + ((2 * Real.pi) ^ 6)⁻¹ *
        ∫ v : ℝ, ‖iteratedDeriv 6 (f : ℝ → ℂ) v‖) := by
  let C : ℝ := (∫ v : ℝ, ‖f v‖) + ((2 * Real.pi) ^ 6)⁻¹ *
    ∫ v : ℝ, ‖iteratedDeriv 6 (f : ℝ → ℂ) v‖
  have hdecay (u : ℝ) : (1 + |u| ^ 6) * ‖(𝓕 f) u‖ ≤ C := by
    exact Real.one_add_pow_mul_norm_fourier_le (f.smooth 6)
      (fun k _ => schwartz_iteratedDeriv_integrable f k) u
  have hpoint (u : ℝ) : |u| ^ 4 * ‖(𝓕 f) u‖ ≤
      (2 * C) * (1 + u ^ 2)⁻¹ := by
    have hx4 : |u| ^ 4 ≤ 1 + |u| ^ 6 := by
      by_cases h : |u| ≤ 1
      · exact (pow_le_one₀ (abs_nonneg u) h).trans (le_add_of_nonneg_right (by positivity))
      · exact (pow_le_pow_right₀ (le_of_lt (lt_of_not_ge h)) (by norm_num : 4 ≤ 6)).trans
          (le_add_of_nonneg_left zero_le_one)
    have hpoly : |u| ^ 4 * (1 + u ^ 2) ≤ 2 * (1 + |u| ^ 6) := by
      rw [← sq_abs]
      nlinarith [pow_nonneg (abs_nonneg u) 6]
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + u ^ 2)).2
    calc
      (|u| ^ 4 * ‖(𝓕 f) u‖) * (1 + u ^ 2) =
          (|u| ^ 4 * (1 + u ^ 2)) * ‖(𝓕 f) u‖ := by ring
      _ ≤ (2 * (1 + |u| ^ 6)) * ‖(𝓕 f) u‖ :=
        mul_le_mul_of_nonneg_right hpoly (norm_nonneg _)
      _ ≤ 2 * C := by nlinarith [hdecay u]
  have hleft : Integrable (fun u : ℝ => |u| ^ 4 * ‖(𝓕 f) u‖) := by
    simpa only [Real.norm_eq_abs] using (𝓕 f).integrable_pow_mul volume 4
  calc
    (∫ u : ℝ, |u| ^ 4 * ‖(𝓕 f) u‖) ≤
        ∫ u : ℝ, (2 * C) * (1 + u ^ 2)⁻¹ :=
      integral_mono hleft (integrable_inv_one_add_sq.const_mul _) hpoint
    _ = 2 * Real.pi * C := by
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
      ring

end TwoCopyBudget


/-! New proof module: MomentBudget -/
noncomputable section
open MeasureTheory Complex FourierTransform
open scoped ContDiff ComplexConjugate NNReal ENNReal BigOperators

namespace PZ
open ImbrieModel.Birth.Stage

/-- Pointwise domination underlying the original all-moments integrability proof,
exported quantitatively without changing the exact source Fourier kernel. -/
theorem moment_point_le_Bm (χ : Cutoff) (m : ℕ) (t : ℝ) :
    |t| ^ m * ‖kχ χ t‖ ≤ ∫ s, Bm χ m (s, t) := by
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

/-- A concrete moment comparison for the exact PZ kernel. -/
theorem kernel_moment_le (χ : Cutoff) (m : ℕ) :
    (∫ t : ℝ, |t| ^ m * ‖kχ χ t‖) ≤
      2 * ∫ s : ℝ, |s| ^ (m + 1) * ‖ψ χ s‖ := by
  have hswap := integral_integral_swap (f := fun s t : ℝ => Bm χ m (s, t))
    (show Integrable (fun p : ℝ × ℝ => Bm χ m (p.1, p.2)) (volume.prod volume) from
      Bm_integrable χ m)
  have hslice (s : ℝ) : (∫ t : ℝ, Bm χ m (s, t)) =
      2 * (|s| ^ (m + 1) * ‖ψ χ s‖) := by
    simp_rw [Bm_slice]
    rw [integral_const_mul]
    have hi : (Set.Icc (-|s|) |s|).indicator (1 : ℝ → ℝ) =
        (Set.Icc (-|s|) |s|).indicator (fun _ => (1 : ℝ)) := rfl
    rw [hi, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc,
      max_eq_left (by linarith [abs_nonneg s])]
    simp only [smul_eq_mul, mul_one, pow_succ]
    ring
  calc
    (∫ t : ℝ, |t| ^ m * ‖kχ χ t‖) ≤ ∫ t : ℝ, ∫ s : ℝ, Bm χ m (s, t) :=
      integral_mono (kχ_moment_integrable χ m) (Bm_integrable χ m).integral_prod_right
        (moment_point_le_Bm χ m)
    _ = ∫ s : ℝ, ∫ t : ℝ, Bm χ m (s, t) := hswap.symm
    _ = 2 * ∫ s : ℝ, |s| ^ (m + 1) * ‖ψ χ s‖ := by
      simp_rw [hslice]
      rw [integral_const_mul]

/-- The c3 sensitivity constant has an explicit physical sixth-derivative budget. -/
theorem c3_le_sixth_budget (χ : Cutoff) :
    c3 χ ≤ 4 * Real.pi * ((∫ v : ℝ, ‖Φ χ v‖) + ((2 * Real.pi) ^ 6)⁻¹ *
      ∫ v : ℝ, ‖iteratedDeriv 6 (Φ χ) v‖) := by
  have h1 := kernel_moment_le χ 3
  have h2 := TwoCopyBudget.fourth_fourier_moment_le (Φs χ)
  change (∫ t : ℝ, |t| ^ 3 * ‖kχ χ t‖) ≤ _
  change (∫ u : ℝ, |u| ^ 4 * ‖ψ χ u‖) ≤
    2 * Real.pi * ((∫ v : ℝ, ‖Φ χ v‖) + ((2 * Real.pi) ^ 6)⁻¹ *
      ∫ v : ℝ, ‖iteratedDeriv 6 (Φ χ) v‖) at h2
  norm_num only [Nat.add_one_sub_one, Nat.reduceAdd] at h1
  nlinarith

end PZ


/-! New proof module: GlueBudget -/
noncomputable section
open Polynomial Real Filter Set Function
open scoped Topology BigOperators

namespace TwoCopyBudget

def gluePoly : ℕ → Polynomial ℝ
  | 0 => 1
  | k + 1 => X ^ 2 * (gluePoly k - (gluePoly k).derivative)

theorem glue_iteratedDeriv (k : ℕ) (x : ℝ) :
    iteratedDeriv k expNegInvGlue x = (gluePoly k).eval x⁻¹ * expNegInvGlue x := by
  induction k generalizing x with
  | zero => simp [gluePoly]
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k expNegInvGlue =
      (fun x => (gluePoly k).eval x⁻¹ * expNegInvGlue x) from funext ih]
    exact (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (gluePoly k) x).deriv

theorem glue_monomial_le (n : ℕ) (x : ℝ) :
    |(x⁻¹) ^ n * expNegInvGlue x| ≤ (n.factorial : ℝ) := by
  by_cases hx : x ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos hx, mul_zero, abs_zero]
    positivity
  · have hx0 : 0 < x := lt_of_not_ge hx
    have hy : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
    have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hpow := Real.pow_div_factorial_le_exp x⁻¹ hy n
    have hpow' : (x⁻¹) ^ n ≤ (n.factorial : ℝ) * Real.exp x⁻¹ := by
      rwa [div_le_iff₀ hf, mul_comm] at hpow
    have heq : expNegInvGlue x = Real.exp (-x⁻¹) := by
      simp [expNegInvGlue, hx]
    rw [heq, abs_of_nonneg (by positivity)]
    calc
      (x⁻¹) ^ n * Real.exp (-x⁻¹) ≤
          ((n.factorial : ℝ) * Real.exp x⁻¹) * Real.exp (-x⁻¹) := by
        exact mul_le_mul_of_nonneg_right hpow' (Real.exp_pos _).le
      _ = (n.factorial : ℝ) := by rw [mul_assoc, ← Real.exp_add]; simp

theorem gluePoly_one : gluePoly 1 = X ^ 2 := by simp [gluePoly]

theorem gluePoly_two : gluePoly 2 = X ^ 4 - 2 * X ^ 3 := by
  rw [gluePoly, gluePoly_one]
  simp only [Polynomial.derivative_X_pow, Nat.cast_ofNat, Nat.reduceSub, Polynomial.C_ofNat]
  ring

theorem gluePoly_three : gluePoly 3 = X ^ 6 - 6 * X ^ 5 + 6 * X ^ 4 := by
  rw [gluePoly, gluePoly_two]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_X_pow, Polynomial.derivative_ofNat, zero_mul, zero_add,
    Nat.cast_ofNat, Nat.reduceSub, Polynomial.C_ofNat]
  ring

theorem gluePoly_four :
    gluePoly 4 = X ^ 8 - 12 * X ^ 7 + 36 * X ^ 6 - 24 * X ^ 5 := by
  rw [gluePoly, gluePoly_three]
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_X_pow, Polynomial.derivative_ofNat, zero_mul, zero_add,
    Nat.cast_ofNat, Nat.reduceSub, Polynomial.C_ofNat]
  ring

theorem gluePoly_five :
    gluePoly 5 = X ^ 10 - 20 * X ^ 9 + 120 * X ^ 8 - 240 * X ^ 7 + 120 * X ^ 6 := by
  rw [gluePoly, gluePoly_four]
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_X_pow, Polynomial.derivative_ofNat, zero_mul, zero_add,
    Nat.cast_ofNat, Nat.reduceSub, Polynomial.C_ofNat]
  ring

theorem gluePoly_six :
    gluePoly 6 = X ^ 12 - 30 * X ^ 11 + 300 * X ^ 10 - 1200 * X ^ 9 +
      1800 * X ^ 8 - 720 * X ^ 7 := by
  rw [gluePoly, gluePoly_five]
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_X_pow, Polynomial.derivative_ofNat, zero_mul, zero_add,
    Nat.cast_ofNat, Nat.reduceSub, Polynomial.C_ofNat]
  ring

def glueBound : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | 2 => 72
  | 3 => 10800
  | 4 => 4233600
  | 5 => 3429216000
  | 6 => 4979221632000
  | _ => 0

theorem glueBound_nonneg (n : ℕ) : 0 ≤ glueBound n := by
  unfold glueBound
  split <;> norm_num

/-- The first six derivatives have concrete global bounds. -/
theorem glue_derivative_le {n : ℕ} (hn : n ≤ 6) (x : ℝ) :
    |iteratedDeriv n expNegInvGlue x| ≤ glueBound n := by
  have h0 := (abs_le.mp (glue_monomial_le 0 x))
  have h2 := (abs_le.mp (glue_monomial_le 2 x))
  have h3 := (abs_le.mp (glue_monomial_le 3 x))
  have h4 := (abs_le.mp (glue_monomial_le 4 x))
  have h5 := (abs_le.mp (glue_monomial_le 5 x))
  have h6 := (abs_le.mp (glue_monomial_le 6 x))
  have h7 := (abs_le.mp (glue_monomial_le 7 x))
  have h8 := (abs_le.mp (glue_monomial_le 8 x))
  have h9 := (abs_le.mp (glue_monomial_le 9 x))
  have h10 := (abs_le.mp (glue_monomial_le 10 x))
  have h11 := (abs_le.mp (glue_monomial_le 11 x))
  have h12 := (abs_le.mp (glue_monomial_le 12 x))
  norm_num [Nat.factorial] at h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rw [glue_iteratedDeriv]
  simp only [← inv_pow] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  interval_cases n
  all_goals
    first
    | rw [gluePoly_one]
    | rw [gluePoly_two]
    | rw [gluePoly_three]
    | rw [gluePoly_four]
    | rw [gluePoly_five]
    | rw [gluePoly_six]
    | rw [show gluePoly 0 = 1 from rfl]
    simp only [Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat, glueBound, one_mul]
    rw [abs_le]
    constructor <;> nlinarith

/-- Denominator in the exact smooth transition quotient. -/
def transitionDenom (x : ℝ) : ℝ := expNegInvGlue x + expNegInvGlue (1 - x)

theorem transitionDenom_smooth {n : ℕ∞} : ContDiff ℝ n transitionDenom := by
  unfold transitionDenom
  exact expNegInvGlue.contDiff.add (expNegInvGlue.contDiff.comp (by fun_prop))

theorem transitionDenom_lower (x : ℝ) : (1 : ℝ) / 9 ≤ transitionDenom x := by
  have htwo : Real.exp 2 ≤ 9 := by
    have he := Real.exp_one_lt_three
    have hep := Real.exp_pos 1
    have e : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, pow_two]
    rw [e]
    nlinarith
  have hhalf : (1 : ℝ) / 9 ≤ expNegInvGlue (1 / 2) := by
    have hi := one_div_le_one_div_of_le (Real.exp_pos 2) htwo
    norm_num [expNegInvGlue, Real.exp_neg] at hi ⊢
    exact hi
  rcases le_total (1 / 2 : ℝ) x with hx | hx
  · exact hhalf.trans ((expNegInvGlue.monotone hx).trans
      (le_add_of_nonneg_right (expNegInvGlue.nonneg _)))
  · have hx' : (1 / 2 : ℝ) ≤ 1 - x := by linarith
    exact hhalf.trans ((expNegInvGlue.monotone hx').trans
      (le_add_of_nonneg_left (expNegInvGlue.nonneg _)))

theorem transition_product :
    (fun x => Real.smoothTransition x * transitionDenom x) = expNegInvGlue := by
  funext x
  unfold Real.smoothTransition transitionDenom
  exact div_mul_cancel₀ _ (Real.smoothTransition.pos_denom x).ne'

theorem transitionDenom_derivative_le {n : ℕ} (hn : n ≤ 6) (x : ℝ) :
    |iteratedDeriv n transitionDenom x| ≤ 2 * glueBound n := by
  have heq : iteratedDeriv n transitionDenom x =
      iteratedDeriv n expNegInvGlue x + (-1 : ℝ) ^ n *
        iteratedDeriv n expNegInvGlue (1 - x) := by
    change iteratedDeriv n (expNegInvGlue + (fun y => expNegInvGlue (1 - y))) x = _
    have hA : ContDiff ℝ n expNegInvGlue := expNegInvGlue.contDiff
    have hB : ContDiff ℝ n (fun y : ℝ => expNegInvGlue (1 - y)) :=
      expNegInvGlue.contDiff.comp (by fun_prop)
    rw [iteratedDeriv_add hA.contDiffAt hB.contDiffAt, iteratedDeriv_comp_const_sub]
    rfl
  rw [heq]
  have ha := glue_derivative_le hn x
  have hb := glue_derivative_le hn (1 - x)
  calc
    |iteratedDeriv n expNegInvGlue x + (-1 : ℝ) ^ n *
        iteratedDeriv n expNegInvGlue (1 - x)| ≤
        |iteratedDeriv n expNegInvGlue x| +
          |(-1 : ℝ) ^ n * iteratedDeriv n expNegInvGlue (1 - x)| := abs_add_le _ _
    _ ≤ 2 * glueBound n := by simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; linarith

/-- The differentiated quotient identity, with its concrete denominator bound. -/
theorem transition_derivative_step (n : ℕ) (x : ℝ) :
    |iteratedDeriv n Real.smoothTransition x| ≤
      9 * (|iteratedDeriv n expNegInvGlue x| +
        ∑ i ∈ Finset.range n, (n.choose i : ℝ) *
          |iteratedDeriv i Real.smoothTransition x| *
          |iteratedDeriv (n - i) transitionDenom x|) := by
  have hS : ContDiff ℝ n Real.smoothTransition := Real.smoothTransition.contDiff
  have hD : ContDiff ℝ n transitionDenom := transitionDenom_smooth
  have hmul := iteratedDeriv_fun_mul (n := n)
    (hS.contDiffAt (x := x)) (hD.contDiffAt (x := x))
  rw [transition_product, Finset.sum_range_succ] at hmul
  simp only [Nat.choose_self, Nat.sub_self, iteratedDeriv_zero, Nat.cast_one, one_mul] at hmul
  have hD := transitionDenom_lower x
  have hD0 : 0 ≤ transitionDenom x := by linarith
  have he : iteratedDeriv n Real.smoothTransition x * transitionDenom x =
      iteratedDeriv n expNegInvGlue x -
        ∑ i ∈ Finset.range n, (n.choose i : ℝ) *
          iteratedDeriv i Real.smoothTransition x *
          iteratedDeriv (n - i) transitionDenom x := by linarith
  have hs : |∑ i ∈ Finset.range n, (n.choose i : ℝ) *
          iteratedDeriv i Real.smoothTransition x *
          iteratedDeriv (n - i) transitionDenom x| ≤
        ∑ i ∈ Finset.range n, (n.choose i : ℝ) *
          |iteratedDeriv i Real.smoothTransition x| *
          |iteratedDeriv (n - i) transitionDenom x| := by
    simpa only [abs_mul, Nat.abs_cast] using
      (Finset.abs_sum_le_sum_abs (s := Finset.range n) (f := fun i => (n.choose i : ℝ) *
        iteratedDeriv i Real.smoothTransition x * iteratedDeriv (n - i) transitionDenom x))
  have hp : |iteratedDeriv n Real.smoothTransition x| * transitionDenom x ≤
      |iteratedDeriv n expNegInvGlue x| +
        ∑ i ∈ Finset.range n, (n.choose i : ℝ) *
          |iteratedDeriv i Real.smoothTransition x| *
          |iteratedDeriv (n - i) transitionDenom x| := by
    calc
      _ = |iteratedDeriv n Real.smoothTransition x * transitionDenom x| := by
        rw [abs_mul, abs_of_nonneg hD0]
      _ ≤ |iteratedDeriv n expNegInvGlue x| +
          |∑ i ∈ Finset.range n, (n.choose i : ℝ) *
            iteratedDeriv i Real.smoothTransition x *
            iteratedDeriv (n - i) transitionDenom x| := by
        rw [he]
        simpa only [sub_eq_add_neg, abs_neg] using
          (abs_add_le (iteratedDeriv n expNegInvGlue x)
            (-(∑ i ∈ Finset.range n, (n.choose i : ℝ) *
              iteratedDeriv i Real.smoothTransition x *
              iteratedDeriv (n - i) transitionDenom x)))
      _ ≤ _ := add_le_add le_rfl hs
  have hl := mul_le_mul_of_nonneg_left hD
    (abs_nonneg (iteratedDeriv n Real.smoothTransition x))
  nlinarith

def transitionBound : ℕ → ℝ
  | 0 => 1
  | 1 => 54
  | 2 => 5832
  | 3 => 1131408
  | 4 => 364569984
  | 5 => 204787180800
  | 6 => 216824753525760
  | _ => 0

theorem transitionBound_nonneg (n : ℕ) : 0 ≤ transitionBound n := by
  unfold transitionBound
  split <;> norm_num

theorem transitionBound_rec {n : ℕ} (h0 : 0 < n) (hn : n ≤ 6) :
    9 * (glueBound n + ∑ i ∈ Finset.range n, (n.choose i : ℝ) *
      transitionBound i * (2 * glueBound (n - i))) ≤ transitionBound n := by
  interval_cases n <;>
    norm_num [glueBound, transitionBound, Finset.sum_range_succ, Nat.choose]

/-- Concrete global bounds for the first six smooth-transition derivatives. -/
theorem transition_derivative_le (n : ℕ) (x : ℝ) (hn : n ≤ 6) :
    |iteratedDeriv n Real.smoothTransition x| ≤ transitionBound n := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [iteratedDeriv_zero, transitionBound]
      rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]
      exact Real.smoothTransition.le_one x
    · have hs : (∑ i ∈ Finset.range n, (n.choose i : ℝ) *
          |iteratedDeriv i Real.smoothTransition x| *
          |iteratedDeriv (n - i) transitionDenom x|) ≤
        ∑ i ∈ Finset.range n, (n.choose i : ℝ) *
          transitionBound i * (2 * glueBound (n - i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i < n := Finset.mem_range.mp hi
        have hSi := ih i hi' x (hi'.le.trans hn)
        have hDi := transitionDenom_derivative_le ((Nat.sub_le n i).trans hn) x
        have hm := mul_le_mul hSi hDi (abs_nonneg _) (transitionBound_nonneg i)
        simpa only [mul_assoc] using
          (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (n.choose i)))
      calc
        _ ≤ 9 * (|iteratedDeriv n expNegInvGlue x| +
            ∑ i ∈ Finset.range n, (n.choose i : ℝ) *
              |iteratedDeriv i Real.smoothTransition x| *
              |iteratedDeriv (n - i) transitionDenom x|) := transition_derivative_step n x
        _ ≤ 9 * (glueBound n + ∑ i ∈ Finset.range n, (n.choose i : ℝ) *
            transitionBound i * (2 * glueBound (n - i))) :=
          mul_le_mul_of_nonneg_left (add_le_add (glue_derivative_le hn x) hs) (by norm_num)
        _ ≤ _ := transitionBound_rec hpos hn

def witnessFormula (t : ℝ) : ℝ := Real.smoothTransition (t ^ 2 - 1)

def witnessJet (n : ℕ) (t : ℝ) : ℝ :=
  let q := t ^ 2 - 1
  match n with
  | 0 => Real.smoothTransition q
  | 1 => 2 * t * iteratedDeriv 1 Real.smoothTransition q
  | 2 => 4 * t ^ 2 * iteratedDeriv 2 Real.smoothTransition q +
      2 * iteratedDeriv 1 Real.smoothTransition q
  | 3 => 8 * t ^ 3 * iteratedDeriv 3 Real.smoothTransition q +
      12 * t * iteratedDeriv 2 Real.smoothTransition q
  | 4 => 16 * t ^ 4 * iteratedDeriv 4 Real.smoothTransition q +
      48 * t ^ 2 * iteratedDeriv 3 Real.smoothTransition q +
      12 * iteratedDeriv 2 Real.smoothTransition q
  | 5 => 32 * t ^ 5 * iteratedDeriv 5 Real.smoothTransition q +
      160 * t ^ 3 * iteratedDeriv 4 Real.smoothTransition q +
      120 * t * iteratedDeriv 3 Real.smoothTransition q
  | 6 => 64 * t ^ 6 * iteratedDeriv 6 Real.smoothTransition q +
      480 * t ^ 4 * iteratedDeriv 5 Real.smoothTransition q +
      720 * t ^ 2 * iteratedDeriv 4 Real.smoothTransition q +
      120 * iteratedDeriv 3 Real.smoothTransition q
  | _ => 0

theorem transition_comp_hasDerivAt (k : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => iteratedDeriv k Real.smoothTransition (t ^ 2 - 1))
      (iteratedDeriv (k + 1) Real.smoothTransition (t ^ 2 - 1) * (2 * t)) t := by
  have hS : HasDerivAt (iteratedDeriv k Real.smoothTransition)
      (iteratedDeriv (k + 1) Real.smoothTransition (t ^ 2 - 1)) (t ^ 2 - 1) := by
    rw [iteratedDeriv_succ]
    have hc : ContDiff ℝ (k + 1 : ℕ) Real.smoothTransition := Real.smoothTransition.contDiff
    exact (hc.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k) _).hasDerivAt
  have hq : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).sub_const 1
  exact hS.comp t hq

theorem witnessJet_hasDerivAt {n : ℕ} (hn : n ≤ 5) (t : ℝ) :
    HasDerivAt (witnessJet n) (witnessJet (n + 1) t) t := by
  have hS := transition_comp_hasDerivAt
  have hp (k : ℕ) := hasDerivAt_pow k t
  have ht := hasDerivAt_id t
  interval_cases n
  · change HasDerivAt (fun t : ℝ => Real.smoothTransition (t ^ 2 - 1))
      (2 * t * iteratedDeriv 1 Real.smoothTransition (t ^ 2 - 1)) t
    convert hS 0 t using 1 <;> first | simp only [iteratedDeriv_zero] | ring
  · convert ((ht.const_mul 2).mul (hS 1 t)) using 1 <;>
      (try funext u) <;> dsimp [witnessJet] <;> norm_num; ring
  · convert (((hp 2).const_mul 4).mul (hS 2 t)).add ((hS 1 t).const_mul 2) using 1 <;>
      (try funext u) <;> dsimp [witnessJet] <;> norm_num; ring
  · convert (((hp 3).const_mul 8).mul (hS 3 t)).add ((ht.const_mul 12).mul (hS 2 t)) using 1 <;>
      (try funext u) <;> dsimp [witnessJet] <;> norm_num; ring
  · convert ((((hp 4).const_mul 16).mul (hS 4 t)).add
        (((hp 2).const_mul 48).mul (hS 3 t))).add ((hS 2 t).const_mul 12) using 1 <;>
      (try funext u) <;> dsimp [witnessJet] <;> norm_num; ring
  · convert ((((hp 5).const_mul 32).mul (hS 5 t)).add
        (((hp 3).const_mul 160).mul (hS 4 t))).add ((ht.const_mul 120).mul (hS 3 t)) using 1 <;>
      (try funext u) <;> dsimp [witnessJet] <;> norm_num; ring

theorem witness_iteratedDeriv_eq {n : ℕ} (hn : n ≤ 6) :
    iteratedDeriv n witnessFormula = witnessJet n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih (by omega)]
    funext t
    exact (witnessJet_hasDerivAt (by omega) t).deriv

/-- Explicit bound on the sixth derivative of the exact witness formula.
The bound is deliberately rounded up to a simple decimal power. -/
theorem witness_formula_sixth_le (t : ℝ) :
    |iteratedDeriv 6 witnessFormula t| ≤ (10 : ℝ) ^ 18 := by
  by_cases ht : |t| ≤ 2
  · rw [witness_iteratedDeriv_eq (by norm_num), witnessJet]
    have h3 := transition_derivative_le 3 (t ^ 2 - 1) (by norm_num)
    have h4 := transition_derivative_le 4 (t ^ 2 - 1) (by norm_num)
    have h5 := transition_derivative_le 5 (t ^ 2 - 1) (by norm_num)
    have h6 := transition_derivative_le 6 (t ^ 2 - 1) (by norm_num)
    norm_num [transitionBound] at h3 h4 h5 h6
    have hs := abs_add_le
      (64 * t ^ 6 * iteratedDeriv 6 Real.smoothTransition (t ^ 2 - 1) +
        480 * t ^ 4 * iteratedDeriv 5 Real.smoothTransition (t ^ 2 - 1) +
        720 * t ^ 2 * iteratedDeriv 4 Real.smoothTransition (t ^ 2 - 1))
      (120 * iteratedDeriv 3 Real.smoothTransition (t ^ 2 - 1))
    have hs' := abs_add_le
      (64 * t ^ 6 * iteratedDeriv 6 Real.smoothTransition (t ^ 2 - 1) +
        480 * t ^ 4 * iteratedDeriv 5 Real.smoothTransition (t ^ 2 - 1))
      (720 * t ^ 2 * iteratedDeriv 4 Real.smoothTransition (t ^ 2 - 1))
    have hs'' := abs_add_le
      (64 * t ^ 6 * iteratedDeriv 6 Real.smoothTransition (t ^ 2 - 1))
      (480 * t ^ 4 * iteratedDeriv 5 Real.smoothTransition (t ^ 2 - 1))
    have hb6 : |64 * t ^ 6 * iteratedDeriv 6 Real.smoothTransition (t ^ 2 - 1)| ≤
        64 * 2 ^ 6 * 216824753525760 := by
      simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64)]
      gcongr
    have hb5 : |480 * t ^ 4 * iteratedDeriv 5 Real.smoothTransition (t ^ 2 - 1)| ≤
        480 * 2 ^ 4 * 204787180800 := by
      simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 480)]
      gcongr
    have hb4 : |720 * t ^ 2 * iteratedDeriv 4 Real.smoothTransition (t ^ 2 - 1)| ≤
        720 * 2 ^ 2 * 364569984 := by
      simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 720)]
      gcongr
    have hb3 : |120 * iteratedDeriv 3 Real.smoothTransition (t ^ 2 - 1)| ≤
        120 * 1131408 := by
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 120)]
      gcongr
    norm_num only [abs_mul, abs_pow] at hs hs' hs''
    norm_num at hs hs' hs'' hb6 hb5 hb4 hb3 ⊢
    linarith
  · have ht' : 2 < |t| := lt_of_not_ge ht
    have he : witnessFormula =ᶠ[nhds t] (fun _ : ℝ => 1) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht'] with y hy
      exact Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs y, abs_nonneg y])
    rw [he.iteratedDeriv_eq 6]
    norm_num [iteratedDeriv_succ, iteratedDeriv_zero]


end TwoCopyBudget

/-! New proof module: PhysicalMomentBudget -/
noncomputable section
open MeasureTheory Complex FourierTransform
open scoped ContDiff ComplexConjugate NNReal ENNReal BigOperators Topology

namespace TwoCopyBudget
open ImbrieModel.Birth.Stage

theorem integral_norm_le_two {f : ℝ → ℂ} (hf : Integrable f) {B : ℝ}
    (hpoint : ∀ x, ‖f x‖ ≤ B) (hzero : ∀ x, 1 < |x| → f x = 0) :
    (∫ x : ℝ, ‖f x‖) ≤ 2 * B := by
  have hi : Integrable ((Set.Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => B)) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  calc
    (∫ x : ℝ, ‖f x‖) ≤ ∫ x : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => B) x := by
      refine integral_mono hf.norm hi fun x => ?_
      by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
      · simpa [hx] using hpoint x
      · have hx' : 1 < |x| := by
          by_contra h
          exact hx (abs_le.mp (le_of_not_gt h))
        simp [hx, hzero x hx']
    _ = 2 * B := by
      rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc]
      norm_num

theorem phi_zero_outside (χ : Cutoff) (x : ℝ) (hx : 1 < |x|) : PZ.Φ χ x = 0 := by
  have h2 : 2 ≤ |2 * Real.pi * x| := by
    rw [abs_mul, abs_of_pos (by positivity)]
    nlinarith [Real.pi_gt_three]
  simp [PZ.Φ, PZ.plat_eq_zero χ h2]

theorem phi_six_zero_outside (χ : Cutoff) (x : ℝ) (hx : 1 < |x|) :
    iteratedDeriv 6 (PZ.Φ χ) x = 0 := by
  have he : PZ.Φ χ =ᶠ[nhds x] (fun _ : ℝ => (0 : ℂ)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
    exact phi_zero_outside χ y hy
  rw [he.iteratedDeriv_eq 6]
  simp

theorem phi_six_norm_le (χ : Cutoff) {C : ℝ}
    (hC : ∀ x, |iteratedDeriv 6 χ.χ x| ≤ C) (x : ℝ) :
    ‖iteratedDeriv 6 (PZ.Φ χ) x‖ ≤ (2 * Real.pi) ^ 6 * C := by
  let p : ℝ → ℂ := fun y => (PZ.plat χ y : ℂ)
  have hpReal : ContDiff ℝ 6 (PZ.plat χ) := (PZ.plat_contDiff χ).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 6)
  have hp : ContDiff ℝ 6 p := ofRealCLM.contDiff.comp hpReal
  have hpbound (y : ℝ) : ‖iteratedDeriv 6 p y‖ ≤ C := by
    have he : p = (fun z : ℝ => PZ.plat χ z • (1 : ℂ)) := by
      funext z
      simp [p]
    rw [he, iteratedDeriv_smul_const hpReal.contDiffAt,
      norm_smul, norm_one, mul_one, Real.norm_eq_abs]
    change |iteratedDeriv 6 (fun z => 1 - χ.χ z) y| ≤ C
    rw [iteratedDeriv_const_sub (by norm_num : 0 < (6 : ℕ)) 1, iteratedDeriv_neg, abs_neg]
    exact hC y
  have hscale := iteratedDeriv_comp_const_smul hp (2 * Real.pi)
  change ‖iteratedDeriv 6 (fun y => p (2 * Real.pi * y)) x‖ ≤ _
  rw [hscale, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (hpbound _) (by positivity)

/-- A fully quantitative physical-derivative budget for the exact source kernel.
The support radius one in the original Phi compact-support proof avoids any change-of-variable
normalization obligation here. -/
theorem c3_le_sup_six (χ : Cutoff) {C : ℝ} (hC0 : 0 ≤ C)
    (hrange : ∀ x, 0 ≤ χ.χ x ∧ χ.χ x ≤ 1)
    (hC : ∀ x, |iteratedDeriv 6 χ.χ x| ≤ C) :
    PZ.c3 χ ≤ 32 * (1 + C) := by
  have hphi : ∀ x, ‖PZ.Φ χ x‖ ≤ 1 := by
    intro x
    simp only [PZ.Φ, Complex.norm_real, Real.norm_eq_abs, PZ.plat]
    have h := hrange (2 * Real.pi * x)
    rw [abs_of_nonneg (by linarith)]
    linarith
  have h0 : (∫ x : ℝ, ‖PZ.Φ χ x‖) ≤ 2 := by
    have hi : Integrable (PZ.Φ χ) := (PZ.Φs χ).integrable
    simpa only [mul_one] using
      integral_norm_le_two (f := PZ.Φ χ) hi hphi (phi_zero_outside χ)
  have h6 : (∫ x : ℝ, ‖iteratedDeriv 6 (PZ.Φ χ) x‖) ≤
      2 * ((2 * Real.pi) ^ 6 * C) :=
    integral_norm_le_two (schwartz_iteratedDeriv_integrable (PZ.Φs χ) 6)
      (phi_six_norm_le χ hC) (phi_six_zero_outside χ)
  have h6' : ((2 * Real.pi) ^ 6)⁻¹ *
      (∫ x : ℝ, ‖iteratedDeriv 6 (PZ.Φ χ) x‖) ≤ 2 * C := by
    calc
      _ ≤ ((2 * Real.pi) ^ 6)⁻¹ * (2 * ((2 * Real.pi) ^ 6 * C)) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = 2 * C := by field_simp
  calc
    PZ.c3 χ ≤ 4 * Real.pi * ((∫ x : ℝ, ‖PZ.Φ χ x‖) + ((2 * Real.pi) ^ 6)⁻¹ *
        ∫ x : ℝ, ‖iteratedDeriv 6 (PZ.Φ χ) x‖) := PZ.c3_le_sixth_budget χ
    _ ≤ 4 * Real.pi * (2 + 2 * C) :=
      mul_le_mul_of_nonneg_left (add_le_add h0 h6') (by positivity)
    _ = 8 * Real.pi * (1 + C) := by ring
    _ ≤ 32 * (1 + C) :=
      mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_le_four]) (by positivity)

/-- Explicit bound for the exact fixed witness formula. In the original source,
the formula hypothesis for Cutoff.witness is rfl. -/
theorem fixed_formula_c3_le (χ : Cutoff) (hχ : χ.χ = witnessFormula) :
    PZ.c3 χ ≤ (10 : ℝ) ^ 20 := by
  have hrange (x : ℝ) : 0 ≤ χ.χ x ∧ χ.χ x ≤ 1 := by
    rw [hχ]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h6 (x : ℝ) : |iteratedDeriv 6 χ.χ x| ≤ (10 : ℝ) ^ 18 := by
    rw [hχ]
    exact witness_formula_sixth_le x
  exact (c3_le_sup_six χ (by positivity) hrange h6).trans (by norm_num)

end TwoCopyBudget

namespace PZ
open ImbrieModel.Birth.Stage

/-- Explicit third-moment budget for the exact fixed cutoff used by F3. -/
theorem c3_witness_le : c3 Cutoff.witness ≤ (10 : ℝ) ^ 20 :=
  TwoCopyBudget.fixed_formula_c3_le Cutoff.witness rfl

end PZ
