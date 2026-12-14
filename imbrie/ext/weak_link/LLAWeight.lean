import Mathlib

/-! # Spatial weight at the exponential gap scale -/
noncomputable section
open Real Filter
namespace WeakLink.LLA

/-- The exponent in the almost-exponential weight, before division by four. -/
def reach (b : ℝ) (n : ℕ) : ℝ := n / (log (exp 1 + b*n))^(1/4 : ℝ)

def spatialWeight (b : ℝ) (n : ℕ) : ℝ := exp (reach b n / 4)

private theorem one_le_log (b : ℝ) (hb : 0 ≤ b) (n : ℕ) :
    1 ≤ log (exp 1 + b*n) :=
  (le_log_iff_exp_le (by positivity)).mpr (by linarith [mul_nonneg hb (Nat.cast_nonneg (α := ℝ) n)])

theorem reach_nonneg {b : ℝ} (hb : 0 ≤ b) (n : ℕ) : 0 ≤ reach b n :=
  div_nonneg (Nat.cast_nonneg n) (rpow_nonneg (zero_le_one.trans (one_le_log b hb n)) _)

theorem reach_le {b : ℝ} (hb : 0 ≤ b) (n : ℕ) : reach b n ≤ n :=
  div_le_self (Nat.cast_nonneg _) (one_le_rpow (one_le_log b hb n) (by norm_num))

theorem spatialWeight_mono {b : ℝ} (hb : 0 ≤ b) : Monotone (spatialWeight b) := by
  intro r n hrn
  apply exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa [reach] using reach_nonneg hb n
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hr
  let k := (n : ℝ) / r
  have hk : 1 ≤ k := (one_le_div hr0).mpr (by exact_mod_cast hrn)
  have hkr : k * r = (n : ℝ) := div_mul_cancel₀ _ hr0.ne'
  have hlr := one_le_log b hb r
  have hln := one_le_log b hb n
  have hlog : log (exp 1 + b*n) ≤ k * log (exp 1 + b*r) := calc
    _ ≤ log (k*(exp 1 + b*r)) := by
      apply log_le_log (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hk (exp_pos 1).le, congrArg (fun x => b*x) hkr]
    _ = log k + log (exp 1 + b*r) := log_mul (by linarith) (by positivity)
    _ ≤ _ := by nlinarith [log_le_sub_one_of_pos (by linarith : 0 < k),
                           mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hlr)]
  have hp := rpow_le_rpow (zero_le_one.trans hln) hlog (by norm_num : (0:ℝ) ≤ 1/4)
  rw [mul_rpow (by linarith) (zero_le_one.trans hlr)] at hp
  have hk' : k^(1/4:ℝ) ≤ k := rpow_le_self_of_one_le hk (by norm_num)
  rw [reach,reach,div_le_div_iff₀ (rpow_pos_of_pos (by linarith) _) (rpow_pos_of_pos (by linarith) _)]
  calc
    _ ≤ (r:ℝ) * (k * (log (exp 1 + b*r))^(1/4:ℝ)) := by
      gcongr
      exact hp.trans (mul_le_mul_of_nonneg_right hk' (rpow_nonneg (by linarith) _))
    _ = _ := by rw [← mul_assoc, mul_comm (r:ℝ) k, hkr]

theorem spatialWeight_clear {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    spatialWeight b n * (1/2 : ℝ)^n ≤ 1 := by
  have he : (1/2 : ℝ)^n = exp (-(n*log 2)) := by
    rw [exp_neg,exp_nat_mul,exp_log (by norm_num),one_div,inv_pow]
  rw [spatialWeight,he,← exp_add,exp_le_one_iff]
  linarith [reach_le hb n, mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) n)]

/-- Every power strictly below one is eventually below any positive constant multiple of the exponent. -/
theorem eventually_rpow_le_reach_div {b β : ℝ} (hb : 0 < b) (hβ : β < 1) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^β ≤ reach b n / c := by
  let d := 1-β
  have hd : 0 < d := sub_pos.mpr hβ
  let B := exp 1 + b
  have hB : 0 < B := by dsimp [B]; positivity
  have ht : Tendsto (fun n : ℕ => exp 1 + b*n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hb)
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (1/4:ℝ) hd).comp_tendsto ht).bound
    (by positivity : 0 < (c*B^d)⁻¹)
  filter_upwards [hsmall,eventually_ge_atTop 1] with n hn hn1
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlog := one_le_log b hb.le n
  have hpos : 0 < (n : ℝ) := by linarith
  have hp := rpow_pos_of_pos (by linarith : 0 < log (exp 1 + b*n)) (1/4:ℝ)
  change ‖(log (exp 1 + b*n))^(1/4:ℝ)‖ ≤ _ * ‖(exp 1 + b*n)^d‖ at hn
  rw [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (rpow_nonneg (by positivity) _)] at hn
  have harg : exp 1 + b*n ≤ B*n := by
    dsimp [B]; nlinarith [mul_le_mul_of_nonneg_left hn' (exp_pos 1).le]
  have hh := rpow_le_rpow (by positivity) harg hd.le
  rw [mul_rpow hB.le hpos.le] at hh
  have hbound := hn.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  have heq : (c*B^d)⁻¹*(B^d*(n:ℝ)^d) = (n:ℝ)^d/c := by
    field_simp
  rw [heq] at hbound
  have hm := mul_le_mul_of_nonneg_left hbound (rpow_nonneg hpos.le β)
  have hsum : (n:ℝ)^β * (n:ℝ)^d = n := by
    rw [← rpow_add hpos, show β+d = 1 by dsimp [d]; ring, rpow_one]
  rw [← mul_div_assoc, hsum, le_div_iff₀ hc] at hm
  rw [reach, le_div_iff₀ hc, le_div_iff₀ hp]
  linarith

theorem eventually_rpow_le_reach {b β : ℝ} (hb : 0 < b) (hβ : β < 1) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^β ≤ reach b n / 4 :=
  eventually_rpow_le_reach_div hb hβ (by norm_num)

/-- The cost of charging each failing interval to each of its sites is summable. -/
theorem summable_width_cost_div {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Summable (fun n : ℕ => 4*n*exp (-(reach b n / c))) := by
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left (4:ℝ)).of_norm_bounded_eventually_nat
  filter_upwards [hl.bound (by norm_num : (0:ℝ) < 1/3),
    eventually_rpow_le_reach_div hb (by norm_num : (1/2:ℝ) < 1) hc, eventually_ge_atTop 1] with n h h' hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  change ‖log (n:ℝ)‖ ≤ (1/3:ℝ)*‖(n:ℝ)^(1/2:ℝ)‖ at h
  rw [Real.norm_of_nonneg (log_nonneg hn'),Real.norm_of_nonneg (rpow_nonneg hn0.le _)] at h
  have hex := exp_le_exp.mpr (show -(reach b n / c) ≤ -(3*log n) by linarith)
  rw [exp_neg (3*log n),show (3:ℝ)*log n = ((3:ℕ):ℝ)*log n by norm_num,
    exp_nat_mul, exp_log hn0] at hex
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ 4*n*((n:ℝ)^3)⁻¹ := by gcongr
    _ = _ := by field_simp

theorem summable_width_cost {b : ℝ} (hb : 0 < b) :
    Summable (fun n : ℕ => 4*n*exp (-(reach b n / 4))) :=
  summable_width_cost_div hb (by norm_num)

end WeakLink.LLA
