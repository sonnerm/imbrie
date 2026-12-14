import imbrie.I1YCntRun

/-! # I1YCntNum · the stage factors `Λ_j = (24 e j)^{1/j}` (stage Y-3, part 5)

Round `i1c`, worker Z2. Log `I1Y_log.md` §3. BT §6's estimate of the attachment sum, for the Lean
count: for `p ≥ 1` and `m ≤ (p−1)/j`,
`(4(2p+1))^m/m! ≤ (12p)^m/m! ≤ (12ep/m)^m = (a t)^m ≤ (a^t)^m = a^{p/j}` with `a = 12 e j ≥ e`,
`t = p/(m j) ≥ 1` (`m^m/m! ≤ e^m`; `a t ≤ a^t` for `a ≥ e`, `t ≥ 1`), and there are
`(p−1)/j + 1 ≤ 2^{p/j}` terms: **`numOK : NumOK j ((24 e j)^{1/j})`** for every `j ≥ 1`. -/

set_option autoImplicit false

noncomputable section

namespace I1YCnt

/-- `a t ≤ a^t` for `a ≥ e`, `t ≥ 1`. -/
theorem mul_le_rpow {a t : ℝ} (ha : Real.exp 1 ≤ a) (ht : 1 ≤ t) : a * t ≤ a ^ t := by
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have ht0 : 0 < t := by linarith
  have hla : 1 ≤ Real.log a := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) ha
  have hlt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
  rw [Real.rpow_def_of_pos ha0, ← Real.exp_log (mul_pos ha0 ht0), Real.log_mul ha0.ne' ht0.ne']
  apply Real.exp_le_exp.mpr
  nlinarith

/-- `x^m/m! ≤ (e x/m)^m` for `m ≥ 1`. -/
theorem pow_div_fact_le {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    x ^ m / (m.factorial : ℝ) ≤ (Real.exp 1 * x / m) ^ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h1 : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp 1 ^ m := by
    have := Real.pow_div_factorial_le_exp (m : ℝ) (le_of_lt hm0) m
    rwa [← Real.exp_one_pow] at this
  have e1 : x ^ m / (m.factorial : ℝ) = (x / m) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by
    rw [div_pow]; field_simp
  have e2 : (Real.exp 1 * x / m) ^ m = (x / m) ^ m * Real.exp 1 ^ m := by
    rw [div_pow, div_pow, mul_pow]; ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **One term**: `(4(2p+1))^m/m! ≤ (12 e j)^{p/j}` for `m j ≤ p`, `p ≥ 1`. -/
theorem term_le {j p m : ℕ} (hj : 1 ≤ j) (hp : 1 ≤ p) (hm : m * j ≤ p) :
    (4 * (2 * (p : ℝ) + 1)) ^ m / (m.factorial : ℝ) ≤
      (12 * Real.exp 1 * j) ^ ((p : ℝ) / j) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hp0 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have ha : Real.exp 1 ≤ 12 * Real.exp 1 * j := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith [Real.exp_pos 1]
  have ha1 : 1 ≤ 12 * Real.exp 1 * j := le_trans (Real.one_le_exp (by norm_num)) ha
  rcases Nat.eq_zero_or_pos m with h0 | hm1
  · subst h0
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact Real.one_le_rpow ha1 (by positivity)
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hmj : (m : ℝ) * j ≤ p := by exact_mod_cast hm
    calc (4 * (2 * (p : ℝ) + 1)) ^ m / (m.factorial : ℝ)
        ≤ (12 * (p : ℝ)) ^ m / (m.factorial : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact pow_le_pow_left₀ (by positivity) (by linarith) m
      _ ≤ (Real.exp 1 * (12 * p) / m) ^ m := pow_div_fact_le (by positivity) hm1
      _ = ((12 * Real.exp 1 * j) * (p / (m * j))) ^ m := by
          congr 1; field_simp
      _ ≤ ((12 * Real.exp 1 * j) ^ ((p : ℝ) / (m * j))) ^ m := by
          gcongr
          apply mul_le_rpow ha
          rw [le_div_iff₀ (by positivity)]; linarith
      _ = (12 * Real.exp 1 * j) ^ ((p : ℝ) / j) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; field_simp

/-- **The stage factor** `Λ_j = (24 e j)^{1/j}`. -/
def Lam (j : ℕ) : ℝ := (24 * Real.exp 1 * j) ^ ((1 : ℝ) / j)

theorem Lam_pow {j : ℕ} (hj : 1 ≤ j) (p : ℕ) : Lam j ^ p = (24 * Real.exp 1 * j) ^ ((p : ℝ) / j) := by
  unfold Lam
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  have : (j : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ j := by exact_mod_cast hj
                           linarith
  field_simp

/-- **`NumOK j (Λ_j)`** for every `j ≥ 1`. -/
theorem numOK {j : ℕ} (hj : 1 ≤ j) : NumOK j (Lam j) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hb : 1 ≤ 24 * Real.exp 1 * j := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨Real.one_le_rpow hb (by positivity), fun p => ?_⟩
  rcases Nat.eq_zero_or_pos p with hp0 | hp1
  · subst hp0
    simp
  · rw [Lam_pow hj]
    set M := (p - 1) / j with hM
    have hMj : M * j ≤ p - 1 := Nat.div_mul_le_self _ _
    have hterm : ∀ m ∈ Finset.range (M + 1), (4 * (2 * (p : ℝ) + 1)) ^ m / (m.factorial : ℝ) ≤
        (12 * Real.exp 1 * j) ^ ((p : ℝ) / j) := by
      intro m hm
      have : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      apply term_le hj hp1
      have : m * j ≤ M * j := Nat.mul_le_mul_right _ this
      omega
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcount : ((M + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((p : ℝ) / j) := by
      have h1 : ((M + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ M := by
        have := Nat.lt_two_pow_self (n := M)
        exact_mod_cast Nat.succ_le_of_lt this
      refine h1.trans ?_
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [le_div_iff₀ hj0]
      have : (M : ℝ) * j ≤ p := by exact_mod_cast (le_trans hMj (Nat.sub_le p 1))
      linarith
    calc ((M + 1 : ℕ) : ℝ) * (12 * Real.exp 1 * j) ^ ((p : ℝ) / j)
        ≤ (2 : ℝ) ^ ((p : ℝ) / j) * (12 * Real.exp 1 * j) ^ ((p : ℝ) / j) := by
          gcongr
      _ = (24 * Real.exp 1 * j) ^ ((p : ℝ) / j) := by
          rw [← Real.mul_rpow (by norm_num) (by positivity)]; ring_nf

end I1YCnt
