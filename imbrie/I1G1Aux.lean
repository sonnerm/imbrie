import Mathlib.Analysis.SpecificLimits.Basic

/-!
# I1G1Aux: geometric-series and power helpers

Helpers only; no statement of a paper file is claimed here.

* geometric tails: `summable_geom_shift`, `tsum_geom_shift` (`Σ_{p ≥ P} x^p = x^P/(1−x)`);
* `succ_le_two_pow` (`p + 1 ≤ 2^p`).
-/

set_option autoImplicit false

namespace I1G1Aux

/-! ## Geometric tails -/

theorem summable_geom_shift {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (P : ℕ) :
    Summable (fun k : ℕ => x ^ (P + k)) := by
  simp only [pow_add]
  exact (summable_geometric_of_lt_one hx0 hx1).mul_left _

theorem tsum_geom_shift {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (P : ℕ) :
    ∑' k : ℕ, x ^ (P + k) = x ^ P / (1 - x) := by
  simp only [pow_add]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hx0 hx1, div_eq_mul_inv]

/-! ## Elementary inequalities -/

theorem succ_le_two_pow (p : ℕ) : p + 1 ≤ 2 ^ p := by
  induction p with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

end I1G1Aux
