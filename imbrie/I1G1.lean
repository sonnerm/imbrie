import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# I1G1: tail bounds for the pointed sums under (G1a)

Paper statements (line numbers at commit `a929821`; IB `i1_bounds.md`):
* `tail_le_pow`, `two_tail_le_rpow`: `Σ_{p≥P} b̃^p ≤ (3/2) b̃^P`,
  `2 Σ_{p≥max(1, ⌈t⌉)} b̃^p ≤ 3 b̃^t` under (G1a) (`b̃ ≤ 1/3`), IB l.1251–1253, l.1310.
-/

set_option autoImplicit false

namespace I1G1

/-- `Σ_{p ≥ P} Π(p) ≤ (3/2) b̃^P` for `P ≥ 1`, under (G1a). -/
theorem tail_le_pow {Pi : ℕ → ℝ} {bt : ℝ} (hbt : 0 ≤ bt) (hG1a : bt ≤ 1 / 3)
    (h0 : ∀ p, 0 ≤ Pi p) (h1 : ∀ p, 1 ≤ p → Pi p ≤ bt ^ p) {P : ℕ} (hP : 1 ≤ P) :
    ∑' k, Pi (P + k) ≤ 3 / 2 * bt ^ P := by
  have hbt1 : bt < 1 := by linarith
  have hgeom : Summable (fun k : ℕ => bt ^ (P + k)) := by
    simp only [pow_add]
    exact (summable_geometric_of_lt_one hbt hbt1).mul_left _
  have hle : ∀ k, Pi (P + k) ≤ bt ^ (P + k) := fun k => h1 _ (hP.trans (Nat.le_add_right P k))
  have hsum : Summable (fun k => Pi (P + k)) :=
    Summable.of_nonneg_of_le (fun _ => h0 _) hle hgeom
  have htsum : ∑' k, bt ^ (P + k) = bt ^ P / (1 - bt) := by
    simp only [pow_add]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hbt hbt1, div_eq_mul_inv]
  have htail : ∑' k, Pi (P + k) ≤ bt ^ P / (1 - bt) :=
    htsum ▸ hsum.tsum_le_tsum hle hgeom
  have h1m : 0 < 1 - bt := by linarith
  have hdiv : bt ^ P / (1 - bt) ≤ 3 / 2 * bt ^ P := by
    rw [div_le_iff₀ h1m]
    have : 0 ≤ bt ^ P * (1 / 3 - bt) := mul_nonneg (pow_nonneg hbt P) (by linarith)
    linarith
  exact htail.trans hdiv

/-- `2 Σ_{p ≥ max(1, ⌈t⌉)} Π(p) ≤ 3 b̃^t` for every real `t`, under (G1a). -/
theorem two_tail_le_rpow {Pi : ℕ → ℝ} {bt : ℝ} (hbt : 0 < bt) (hG1a : bt ≤ 1 / 3)
    (h0 : ∀ p, 0 ≤ Pi p) (h1 : ∀ p, 1 ≤ p → Pi p ≤ bt ^ p) (t : ℝ) :
    2 * ∑' k, Pi (max 1 ⌈t⌉₊ + k) ≤ 3 * bt ^ t := by
  have htP : t ≤ ((max 1 ⌈t⌉₊ : ℕ) : ℝ) :=
    (Nat.le_ceil t).trans (by exact_mod_cast le_max_right 1 ⌈t⌉₊)
  have h := tail_le_pow hbt.le hG1a h0 h1 (le_max_left 1 ⌈t⌉₊)
  have h2 : bt ^ (max 1 ⌈t⌉₊) ≤ bt ^ t := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hbt (by linarith) htP
  linarith

end I1G1
