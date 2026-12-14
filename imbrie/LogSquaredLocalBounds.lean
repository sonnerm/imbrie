import imbrie.LogSquaredBounds

/-! # Spatial weight retained by discarded interactions -/
noncomputable section
open BoundedMBL Filter
namespace ImbrieModel.Multiscale.LogSquaredSweep
open FiniteOrder

/-- Spend a fixed part of the spatial weight when an interval is discarded.
Subsequent rotations transport this bank at the same stepwise weight loss. -/
def errorWeight (k : ℕ) (t : ℝ) := μ k t - t/128

def discardPrice (n : ℕ) (t : ℝ) := Real.exp (-((n:ℝ)+2)*t/2)

def errorPrice (n k : ℕ) (t : ℝ) := ((2:ℝ)^k-1)*discardPrice n t

theorem errorPrice_nonneg (n k : ℕ) (t : ℝ) : 0 ≤ errorPrice n k t :=
  mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (Real.exp_pos _).le

theorem errorPrice_succ (n k : ℕ) (t : ℝ) :
    errorPrice n (k+1) t = 2*errorPrice n k t + discardPrice n t := by
  unfold errorPrice
  rw [pow_succ]
  ring

theorem discard_price {n k w : ℕ} {t : ℝ} (ht : 0 ≤ t) (wide : 64*(n+2) ≤ w) :
    Real.exp (-((μ (k+1) t-errorWeight (k+1) t)*w))*mass (k+1) t ≤ discardPrice n t := by
  have cap : 64*((n:ℝ)+2) ≤ w := by exact_mod_cast wide
  have small := (mass_le ht (k+1)).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  apply (mul_le_of_le_one_right (Real.exp_pos _).le small).trans
  apply Real.exp_le_exp.mpr
  unfold errorWeight
  nlinarith only [mul_le_mul_of_nonneg_right cap ht]

theorem finish_local_budget (n : ℕ) {t : ℝ} (ht : 4 ≤ t) :
    mass n t + errorPrice n n t ≤ Real.exp (-(1/4)*t*n) := by
  have grow : 2 ≤ Real.exp (t/4) := by linarith only [ht,Real.add_one_le_exp (t/4)]
  have power := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) grow n
  rw [← Real.exp_nat_mul] at power
  have e : errorPrice n n t ≤ mass n t := by
    unfold errorPrice discardPrice
    apply (mul_le_mul_of_nonneg_right ((sub_le_self _ zero_le_one).trans power) (Real.exp_pos _).le).trans_eq
    unfold mass order
    rw [← Real.exp_add]
    congr 1
    ring
  have two : 2 ≤ Real.exp t := by linarith only [ht,Real.add_one_le_exp t]
  calc
    _ ≤ 2*mass n t := by linarith only [e]
    _ ≤ Real.exp t*mass n t := mul_le_mul_of_nonneg_right two (Real.exp_pos _).le
    _ = _ := by unfold mass order; rw [← Real.exp_add]; congr 1; ring

end ImbrieModel.Multiscale.LogSquaredSweep
