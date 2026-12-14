import imbrie.LogCubedEpochRates

/-! # The stopping depth and volume cutoff of the geometric epoch schedule -/
noncomputable section
open Filter
namespace ImbrieModel.Multiscale.LogPower
open LogCubedEpochRates

/-- Stop while the working weight still grows at least as the square root
of the coupling logarithm, up to its initial numerical factor. -/
def cheapDepth (t : ℝ) : ℕ := ⌊Real.log t/(2*Real.log 1024)⌋₊

def cheapCutoff (t : ℝ) : ℝ := Real.exp (exponent (cheapDepth t) t/2)

private theorem logBase : 1 ≤ Real.log 1024 :=
  (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith only [Real.exp_one_lt_d9])

theorem cheapDepth_le_log {t : ℝ} (ht : 1 ≤ t) : (cheapDepth t:ℝ) ≤ Real.log t := by
  have den : 1 ≤ 2*Real.log 1024 := by linarith only [logBase]
  exact (Nat.floor_le (div_nonneg (Real.log_nonneg ht) (by linarith only [den]))).trans
    (div_le_self (Real.log_nonneg ht) den)

theorem pow_le_sqrt_of_le_cheapDepth {t : ℝ} (ht : 1 ≤ t) {k : ℕ} (hk : k ≤ cheapDepth t) :
    (1024:ℝ)^k ≤ Real.sqrt t := by
  have hbase : 0 < 2*Real.log 1024 := by linarith only [logBase]
  have kt : (k:ℝ) ≤ Real.log t/(2*Real.log 1024) :=
    (Nat.cast_le.mpr hk).trans (Nat.floor_le (div_nonneg (Real.log_nonneg ht) hbase.le))
  apply (Real.log_le_log_iff (by positivity) (Real.sqrt_pos.2 (zero_lt_one.trans_le ht))).mp
  rw [Real.log_pow,Real.log_sqrt (zero_le_one.trans ht)]
  linarith only [(le_div_iff₀ hbase).mp kt]

theorem weight_eq_div (k : ℕ) (t : ℝ) :
    initialWeight k t = t/1000000/(1024:ℝ)^k := by
  induction k with
  | zero => unfold initialWeight; norm_num [coefficients]; ring
  | succ k ih => rw [initialWeight_succ,ih,pow_succ]; ring

theorem weight_lower {t : ℝ} (ht : 1 ≤ t) {k : ℕ} (hk : k ≤ cheapDepth t) :
    Real.sqrt t/1000000 ≤ initialWeight k t := by
  rw [weight_eq_div,le_div_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left (pow_le_sqrt_of_le_cheapDepth ht hk) (Real.sqrt_nonneg t)
  nlinarith only [h,Real.sq_sqrt (zero_le_one.trans ht)]

/-- All handoffs up to the stopping index have warm working weight and a
mass exponent at least t, at one common threshold. -/
theorem eventually_depth_room : ∀ᶠ t : ℝ in atTop, ∀ k ≤ cheapDepth t,
    t ≤ exponent k t ∧ 2048 ≤ initialWeight k t := by
  filter_upwards [eventually_ge_atTop ((4096000000:ℝ)^2)] with t large
  have ht : 1 ≤ t := by linarith only [large]
  have root : 2048000000 ≤ Real.sqrt t := by
    nlinarith only [Real.sq_sqrt (zero_le_one.trans ht),Real.sqrt_nonneg t, large]
  have warm (j : ℕ) (hj : j ≤ cheapDepth t) : 2048 ≤ initialWeight j t := by
    linarith only [weight_lower ht hj,root]
  intro k hk
  refine ⟨?_,warm k hk⟩
  induction k with
  | zero =>
    dsimp [exponent,coefficients]
    nlinarith only [mul_le_mul_of_nonneg_right (show (4096000000:ℝ) ≤ t by linarith only [large]) (zero_le_one.trans ht)]
  | succ k ih =>
    have prev := ih (by omega)
    have hw := warm k (by omega)
    rw [exponent_succ]
    nlinarith only [mul_le_mul_of_nonneg_right hw ((zero_le_one.trans ht).trans prev),prev,ht]

end ImbrieModel.Multiscale.LogPower
