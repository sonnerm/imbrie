import imbrie.QPConstExGeom

/-! Numerical series estimates for the F3 born-cell bounds. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace QPLiveMBornSum

private theorem ratio_pow : (17 / 10 : ℝ) ^ (-(3 : ℝ) / 10) ≤ 9 / 10 := by
  have hp : 0 < (17 / 10 : ℝ) ^ (-(3 : ℝ) / 10) := Real.rpow_pos_of_pos (by norm_num) _
  have h10 : ((17 / 10 : ℝ) ^ (-(3 : ℝ) / 10)) ^ 10 = (10 / 17 : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg]
  by_contra h
  have ht := pow_lt_pow_left₀ (lt_of_not_ge h) (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num : (10 : ℕ) ≠ 0)
  rw [h10] at ht
  norm_num at ht

private theorem neg_bound (s : ℕ) :
    ((QPConstEx.parT.a (s + 1) : ℕ) : ℝ) ^ (-(3 : ℝ) / 10) ≤ (9 / 10 : ℝ) ^ s := by
  have hb : (17 / 10 : ℝ) ^ s ≤ ((QPConstEx.parT.a (s + 1) : ℕ) : ℝ) := by
    have h := QPConstEx.aT_ge_pow (s + 1)
    rw [QPConstEx.parT_a]
    have hp : 0 ≤ (17 / 10 : ℝ) ^ s := by positivity
    rw [pow_succ] at h
    nlinarith
  calc
    _ ≤ ((17 / 10 : ℝ) ^ s) ^ (-(3 : ℝ) / 10) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hb (by norm_num)
    _ = ((17 / 10 : ℝ) ^ (-(3 : ℝ) / 10)) ^ s := by
      rw [← Real.rpow_natCast (17 / 10 : ℝ) s, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul_natCast (by norm_num)]
      congr 1
      ring
    _ ≤ (9 / 10 : ℝ) ^ s := pow_le_pow_left₀ (by positivity) ratio_pow _

theorem sum_negative (j : ℕ) :
    (∑ s ∈ Finset.range j, (216 / 10^16 : ℝ) *
      ((QPConstEx.parT.a (s + 1) : ℕ) : ℝ) ^ (-(3 : ℝ) / 10)) ≤ 1 / 10^12 := by
  have hsum : ∀ n : ℕ, (∑ s ∈ Finset.range n, (9 / 10 : ℝ) ^ s) ≤ 10 := by
    intro n
    have hs := geom_sum_mul (9 / 10 : ℝ) n
    have hn : 0 ≤ (9 / 10 : ℝ) ^ n := by positivity
    nlinarith
  calc
    _ ≤ ∑ s ∈ Finset.range j, (216 / 10^16 : ℝ) * (9 / 10 : ℝ) ^ s := by
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left (neg_bound s) (by norm_num)
    _ = (216 / 10^16 : ℝ) * ∑ s ∈ Finset.range j, (9 / 10 : ℝ) ^ s := by rw [Finset.mul_sum]
    _ ≤ 1 / 10^12 := by nlinarith [hsum j]

private theorem sum_scale (j : ℕ) :
    (∑ s ∈ Finset.range j, ((QPConstEx.aT (s + 1) : ℕ) : ℝ)) ≤
      (17 / 7 : ℝ) * QPConstEx.aT j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hr := (QPConstEx.aT_ratio j).1
    nlinarith

theorem sum_positive (j : ℕ) :
    (∑ s ∈ Finset.range j, (2 * 216^2 / 10^16 : ℝ) *
      ((QPConstEx.parT.a (s + 1) : ℕ) : ℝ) ^ ((7 : ℝ) / 10)) ≤
      (525 - 3672 / 7 : ℝ) * QPConstEx.parT.a j := by
  have hscale : ∀ s, (1 : ℝ) ≤ QPConstEx.aT (s + 1) := by
    intro s
    exact_mod_cast (show 1 ≤ QPConstEx.aT (s + 1) by have := QPConstEx.aT_ge s; omega)
  have hn : (0 : ℝ) ≤ QPConstEx.aT j := by positivity
  calc
    _ ≤ ∑ s ∈ Finset.range j, (2 * 216^2 / 10^16 : ℝ) * QPConstEx.aT (s + 1) := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [QPConstEx.parT_a]
      calc
        _ ≤ ((QPConstEx.aT (s + 1) : ℕ) : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (hscale s) (by norm_num)
        _ = _ := Real.rpow_one _
    _ = (2 * 216^2 / 10^16 : ℝ) * ∑ s ∈ Finset.range j, (QPConstEx.aT (s + 1) : ℝ) := by rw [Finset.mul_sum]
    _ ≤ (525 - 3672 / 7 : ℝ) * QPConstEx.parT.a j := by
      rw [QPConstEx.parT_a]
      nlinarith [sum_scale j]

end QPLiveMBornSum
