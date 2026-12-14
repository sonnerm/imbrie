import imbrie.GraphPassingRun

/-! # Integer lengths for jumps and diagonal bridges (Fable §75.2a) -/

namespace ImbrieModel.GraphRotation

/-- The scale increment is at most eight ninths of the current cutoff
from scale two onwards. -/
theorem cut_step_upper {k : ℕ} (hk : 2 ≤ k) :
    9 * (cut (k+1) - cut k) ≤ 8 * cut k := by
  by_cases h : k < 7
  · interval_cases k <;> norm_num [cut]
  have large : (72 : ℚ) ≤ (15/8 : ℚ)^k :=
    le_trans (by norm_num : (72 : ℚ) ≤ (15/8 : ℚ)^7)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have lower := Nat.le_ceil ((15/8 : ℚ)^k)
  have upper := Nat.ceil_lt_add_one (by positivity : 0 ≤ (15/8 : ℚ)^(k+1))
  change ((cut (k+1) : ℕ) : ℚ) < _ at upper
  change _ ≤ ((cut k : ℕ) : ℚ) at lower
  rw [pow_succ] at upper
  have bound : 9 * cut (k+1) ≤ 17 * cut k := by
    exact_mod_cast (show (9 : ℚ) * cut (k+1) ≤ 17 * cut k by linarith)
  omega

/-- Three sevenths of the next cutoff is always available in the increment. -/
theorem cut_step_lower (k : ℕ) : 3 * cut (k+1) ≤ 7 * (cut (k+1) - cut k) := by
  by_cases h : k < 5
  · interval_cases k <;> norm_num [cut]
  have large : (14 : ℚ) ≤ (15/8 : ℚ)^k :=
    le_trans (by norm_num : (14 : ℚ) ≤ (15/8 : ℚ)^5)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have upper := Nat.ceil_lt_add_one (by positivity : 0 ≤ (15/8 : ℚ)^k)
  have lower := Nat.le_ceil ((15/8 : ℚ)^(k+1))
  change ((cut k : ℕ) : ℚ) < _ at upper
  change _ ≤ ((cut (k+1) : ℕ) : ℚ) at lower
  rw [pow_succ] at lower
  have bound : 7 * cut k ≤ 4 * cut (k+1) := by
    exact_mod_cast (show (7 : ℚ) * cut k ≤ 4 * cut (k+1) by linarith)
  omega

theorem cut_step_lower_sharp : 3 * cut 3 = 7 * (cut 3 - cut 2) := by norm_num [cut]

def jumpLen (span k : ℕ) := max span (cut (k+1) - cut k)

theorem jumpLen_band (span k : ℕ) : cut (k+1) ≤ jumpLen span k + cut k := by
  have := le_max_right span (cut (k+1) - cut k)
  unfold jumpLen
  omega

theorem jumpLen_upper {span k d : ℕ} (hk : 2 ≤ k) (lo : cut k ≤ d)
    (long : 8 * span < 7 * d) : 9 * jumpLen span k ≤ 8 * d := by
  have := cut_step_upper hk
  unfold jumpLen
  omega

/-- Degree two has the special singleton price. Higher degrees pay the
ceiling of three halves of the interval cardinality. -/
def gapLen (span degree : ℕ) := if degree = 2 then 1 else (3 * span + 1) / 2

theorem gapLen_quadratic : gapLen 1 2 = 1 := rfl

theorem gapLen_span {span d : ℕ} (hd : 4 ≤ d) : 3 * span ≤ 2 * gapLen span d := by
  simp [gapLen, show d ≠ 2 by omega]
  omega

theorem gapLen_upper {span d : ℕ} (hd : 4 ≤ d) (diag : 2 * span ≤ d) :
    8 * gapLen span d ≤ 7 * d := by
  simp [gapLen, show d ≠ 2 by omega]
  omega

/-- Under the short-word test, the unused part of the gap length
and the floating length must both fit in the one-eighth allowance. -/
theorem short_floating_length {span pinned gapSpan gaps floating : ℕ}
    (short : 7 * (pinned + gaps + floating) ≤ 8 * span)
    (cover : span ≤ pinned + gapSpan) (waste : 3 * gapSpan ≤ 2 * gaps) :
    7 * floating ≤ pinned := by omega

/-- A degree-two singleton occupies its full assigned length. Its cost
therefore appears in the numerator of this length-only bound. -/
theorem short_floating_with_singletons {span pinned singles gapSpan gaps floating : ℕ}
    (short : 7 * (pinned + singles + gaps + floating) ≤ 8 * span)
    (cover : span ≤ pinned + singles + gapSpan) (waste : 3 * gapSpan ≤ 2 * gaps) :
    7 * floating ≤ pinned + singles := by omega

/-- A factor of two between child lengths converts the length estimate
to the two-ninths bound on the number of floating children. -/
theorem short_floating_count {p f pinned floating lo : ℕ} (positive : 0 < lo)
    (lower : f * lo ≤ floating) (upper : pinned ≤ p * (2 * lo))
    (budget : 7 * floating ≤ pinned) : 9 * f ≤ 2 * (p+f) := by
  have bound : (7*f)*lo ≤ (2*p)*lo := calc
    _ = 7*(f*lo) := Nat.mul_assoc ..
    _ ≤ 7*floating := Nat.mul_le_mul_left _ lower
    _ ≤ p*(2*lo) := budget.trans upper
    _ = _ := by ring
  have := Nat.le_of_mul_le_mul_right bound positive
  omega

end ImbrieModel.GraphRotation
