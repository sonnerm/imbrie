import imbrie.QUJetF3

/-! # Numerical bound on the through-site inventory of all three prefix sectors -/

set_option autoImplicit false
noncomputable section
open PX.SB
open ImbrieModel.Prefix.Inventory (growth)

namespace QAJet

theorem lam_le {j : ℕ} (hj : 1 ≤ j) (h : j ≤ 39) : I1YCnt.Lam j ≤ 144 * Real.exp 24 := by
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h39 : (j : ℝ) ≤ 39 := by exact_mod_cast h
  have ht : 1 ≤ 24 * Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hb : 1 ≤ 24 * Real.exp 1 * j := one_le_mul_of_one_le_of_one_le ht h1
  have hr : (1:ℝ) / j ≤ 1 := (div_le_one (by linarith)).2 h1
  calc
    I1YCnt.Lam j ≤ (24 * Real.exp 1 * j) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hb hr
    _ ≤ 24 * Real.exp 1 * 39 := by rw [Real.rpow_one]; gcongr
    _ ≤ 144 * Real.exp 24 := by
      have h23 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (23:ℝ)) (Real.exp_pos 1).le
      rw [show Real.exp 24 = Real.exp 1 * Real.exp 23 by rw [← Real.exp_add]; norm_num]
      linarith only [h23, Real.exp_pos 1]

theorem dt_le (k : ℕ) (hk : k ≤ 39) : I1YCnt.Dt I1YCnt.Lam k ≤ growth 1 ^ (3*k) := by
  induction k with
  | zero => simp [I1YCnt.Dt]
  | succ k ih =>
    rw [I1YCnt.Dt, Nat.mul_succ, pow_add]
    have h1 := (I1YCnt.numOK (Nat.succ_pos k)).1
    exact mul_le_mul (ih (by omega))
      ((lam_le (Nat.succ_pos k) hk).trans QUJetF3.base_le_growth)
      (zero_le_one.trans h1) (pow_nonneg (zero_le_one.trans growth_one_ge) _)

theorem dpre_le (P : PX.Params) (h : K P = 39) {ε : ℝ} (he : 0 < ε)
    (hg : ε * growth 1 ^ 80 ≤ 1) : I1YInvR.Dpre P ≤ (ε ^ 2)⁻¹ := by
  have hb : I1YInvR.Dpre P ≤ growth 1 ^ 160 := by
    unfold I1YInvR.Dpre
    rw [h]
    exact (dt_le 39 le_rfl).trans (pow_le_pow_right₀ growth_one_ge (by norm_num))
  rw [← one_div]
  refine hb.trans ((le_div_iff₀ (by positivity)).2 ?_)
  have hh := pow_le_pow_left₀ (mul_nonneg he.le (pow_nonneg
    (zero_le_one.trans growth_one_ge) _)) hg 2
  rw [one_pow, mul_pow, ← pow_mul] at hh
  rw [mul_comm]
  exact hh

end QAJet
