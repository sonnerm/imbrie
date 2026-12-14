import imbrie.PXCountDefs

/-! # PY · schedule and shell-schedule helpers for the crowding port

Provides the schedule `a1` (`1, 2, 4, 6, 8, 12, 16, 24, …`), the shell schedule `ash1`
(`a1 k` for `k < 2`, `a1 k / 2` for `k ≥ 2`), their parity formulas, and `Lam_nonneg`. -/

noncomputable section

namespace PX.CrowdInst

/-- The schedule: `1, 2, 4, 6, 8, 12, 16, 24, …`. -/
def a1 (k : ℕ) : ℕ :=
  if k = 0 then 1 else if k = 1 then 2 else (if k % 2 = 0 then 4 else 6) * 2 ^ ((k - 2) / 2)

/-- `a′_k`: `a_k` for `k < 2`, `⌊a_k/2⌋` after. -/
def ash1 (k : ℕ) : ℕ := if k < 2 then a1 k else a1 k / 2

theorem a1_zero : a1 0 = 1 := by simp [a1]
theorem a1_one : a1 1 = 2 := by simp [a1]
theorem a1_even (j : ℕ) : a1 (2 * j + 2) = 4 * 2 ^ j := by
  have h1 : (2 * j + 2) % 2 = 0 := by omega
  simp [a1, h1]
theorem a1_odd (j : ℕ) : a1 (2 * j + 3) = 6 * 2 ^ j := by
  have h1 : (2 * j + 3) % 2 = 1 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  simp [a1, h1, h2]
theorem ash1_zero : ash1 0 = 1 := by simp [ash1, a1_zero]
theorem ash1_one : ash1 1 = 2 := by simp [ash1, a1_one]
theorem ash1_even (j : ℕ) : ash1 (2 * j + 2) = 2 * 2 ^ j := by
  have : ¬ (2 * j + 2 < 2) := by omega
  simp only [ash1, this, ↓reduceIte, a1_even]; omega
theorem ash1_odd (j : ℕ) : ash1 (2 * j + 3) = 3 * 2 ^ j := by
  have : ¬ (2 * j + 3 < 2) := by omega
  simp only [ash1, this, ↓reduceIte, a1_odd]; omega

theorem one_le_ash1 (k : ℕ) : 1 ≤ ash1 k := by
  rcases k with _ | _ | k
  · simp [ash1_zero]
  · simp [ash1_one]
  · obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · have := ash1_even j; have := Nat.one_le_two_pow (n := j)
      show 1 ≤ ash1 (2 * j + 2)
      omega
    · have h := ash1_odd j; have := Nat.one_le_two_pow (n := j)
      have e : 2 * j + 1 + 2 = 2 * j + 3 := by ring
      rw [e, h]; omega

theorem ash1_term_nonneg (k : ℕ) :
    0 ≤ Real.log (Real.exp 1 * ash1 k) / ash1 k := by
  have h1 : (1 : ℝ) ≤ ash1 k := by exact_mod_cast one_le_ash1 k
  apply div_nonneg _ (by linarith)
  apply Real.log_nonneg
  have := Real.add_one_le_exp (1 : ℝ)
  exact one_le_mul_of_one_le_of_one_le (by linarith) h1

theorem Lam_nonneg : 0 ≤ Count.Lam ash1 := by
  unfold Count.Lam
  exact tsum_nonneg fun k => ash1_term_nonneg k

end PX.CrowdInst
