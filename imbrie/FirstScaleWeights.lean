import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # A logarithmic first-scale weight

Write |γ| = exp(-t). Both spatial weights grow linearly with t. The estimates
below give a concrete uniform gain in the remainder at the first rotation.
-/

namespace ImbrieModel

theorem first_scale_prices (t : ℝ) (ht : 1000 ≤ t) :
    let g := Real.exp (-t)
    let ε := Real.exp (-t/20)
    let μ := t/20
    let ν := t/40
    let a := 3 * Real.exp (3*μ) * (g/ε)
    let b := Real.exp μ * g
    let q := 4 * Real.exp 1 * a / (μ-ν)
    q < 1 ∧ 3*b*q/(1-q) ≤ Real.exp (-(3*t/2)) := by
  dsimp only
  let a := 3 * Real.exp (-4*t/5)
  let b := Real.exp (-19*t/20)
  let q := 4 * Real.exp 1 * a / (t/20 - t/40)
  have ae : 3 * Real.exp (3*(t/20)) * (Real.exp (-t)/Real.exp (-t/20)) = a := by
    rw [← Real.exp_sub, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have be : Real.exp (t/20) * Real.exp (-t) = b := by
    rw [← Real.exp_add]; congr 1; ring
  rw [ae]
  change q < 1 ∧ 3 * (Real.exp (t/20) * Real.exp (-t)) * q / (1-q) ≤ _
  rw [be]
  have qb : q ≤ 36 * Real.exp (-4*t/5) := by
    apply (div_le_iff₀ (by linarith : 0 < t/20 - t/40)).mpr
    calc
      _ ≤ 36 * Real.exp (-4*t/5) := by
        dsimp [a]
        nlinarith only [mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le
          (Real.exp_pos (-4*t/5)).le]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
  have qhalf : q ≤ 1/2 := by
    refine qb.trans ?_
    rw [show -4*t/5 = -(4*t/5) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (4*t/5)]
  refine ⟨by linarith, (div_le_iff₀ (by linarith)).mpr ?_⟩
  have prodBound : 3*b*q ≤ 108 * Real.exp (-7*t/4) := by
    calc
      _ ≤ 3*b*(36*Real.exp (-4*t/5)) := mul_le_mul_of_nonneg_left qb (by dsimp [b]; positivity)
      _ = 108 * (Real.exp (-19*t/20) * Real.exp (-4*t/5)) := by dsimp [b]; ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have ex : Real.exp (-(3*t/2)) = Real.exp (-7*t/4) * Real.exp (t/4) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [ex]
  have scale : 216 ≤ Real.exp (t/4) := by linarith [Real.add_one_le_exp (t/4)]
  calc
    _ ≤ 108 * Real.exp (-7*t/4) := prodBound
    _ ≤ (Real.exp (-7*t/4) * Real.exp (t/4)) * (1/2) := by
      nlinarith only [mul_le_mul_of_nonneg_left scale (Real.exp_pos (-7*t/4)).le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end ImbrieModel
