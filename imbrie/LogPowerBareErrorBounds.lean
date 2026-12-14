import imbrie.LogCubedBareResponseRates
import imbrie.LogSquaredLocalBounds

/-! # Field-response budget for the errors saved during the bare sweep -/
noncomputable section
namespace ImbrieModel.Multiscale.LogCubedBareResponse
open LogSquaredSweep FiniteOrder

def errorSlope (k : ℕ) (t : ℝ) := 2*((2:ℝ)^k-1)*sourceRate 0 t

theorem errorSlope_nonneg (k : ℕ) (t : ℝ) : 0 ≤ errorSlope k t :=
  mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))) (Real.exp_pos _).le

theorem errorSlope_succ (k : ℕ) (t : ℝ) :
    errorSlope (k+1) t = 2*errorSlope k t+2*sourceRate 0 t := by
  unfold errorSlope
  rw [pow_succ]
  ring

theorem errorPrice_le_bulk {k n : ℕ} {t : ℝ} (step : k ≤ n) (ht : 4 ≤ t) :
    errorPrice n k t ≤ bulkMass t := by
  have grow : 2 ≤ Real.exp (t/2) := by linarith only [ht,Real.add_one_le_exp (t/2)]
  have power := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) grow k
  rw [← Real.exp_nat_mul] at power
  unfold errorPrice discardPrice bulkMass
  apply (mul_le_mul_of_nonneg_right ((sub_le_self _ zero_le_one).trans power) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  have count : (k:ℝ) ≤ n := by exact_mod_cast step
  nlinarith only [mul_le_mul_of_nonneg_right count (by linarith only [ht] : 0 ≤ t),ht]

/-- The part of the generator derivative acting on the discarded bank
is already paid by the estimate for the derivative of the full correction. -/
theorem transport_slope_budget {q b d h r s z p : ℝ} (q0 : 0 ≤ q) (half : q ≤ 1/2)
    (d0 : 0 ≤ d) (b0 : 0 ≤ b) (hsmall : h ≤ b) (r0 : 0 ≤ r) (s0 : 0 ≤ s)
    (z0 : 0 ≤ z) (price : correctionSlope q b b d r s ≤ p) :
    z+((d*h)*(q/(1-q)^2)+z*q/(1-q))+p ≤ 2*z+2*p := by
  have den : 0 < 1-q := by linarith
  have gp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show h ≤ b+2*b by linarith only [hsmall,b0]) d0)
    (div_nonneg q0 (sq_nonneg (1-q)))
  have rest : 0 ≤ (r+2*s)*q/(1-q) := by positivity
  have old := (div_le_iff₀ den).mpr
    (show z*q ≤ z*(1-q) from mul_le_mul_of_nonneg_left (by linarith only [half]) z0)
  unfold correctionSlope at price
  linarith only [gp,rest,old,price]

end ImbrieModel.Multiscale.LogCubedBareResponse
