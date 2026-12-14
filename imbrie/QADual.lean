import imbrie.QAGaugeGateBudget

/-! # Two rates for the same run
The faster estimate carries a growing prefactor. Only short-shell differences
use that prefactor in the slower estimate, where the shell grade absorbs it. -/

set_option autoImplicit false
noncomputable section
open QAGauge.Triangle

namespace QADual

def reserve (W ε : ℝ) (j : ℕ) : ℝ := W * ε ^ (-(QPConstEx.aT (j+1) : ℝ))

variable {W ε : ℝ}

theorem toll_bounds (j : ℕ) : 0 ≤ toll j ∧ toll j ≤ 1/16 := by
  unfold toll
  exact ⟨by positivity, mul_le_of_le_one_right (by norm_num)
    (pow_le_one₀ (by norm_num) (by norm_num))⟩

theorem reserve_ge (hW : 0 ≤ W) (he : 0 < ε) (hu : ε ≤ 1) (j : ℕ) :
    W ≤ reserve W ε j :=
  le_mul_of_one_le_right hW (Real.one_le_rpow_of_pos_of_le_one_of_nonpos he hu (by simp))

theorem reserve_mono (hW : 0 ≤ W) (he : 0 < ε) (hu : ε ≤ 1) :
    Monotone (reserve W ε) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge he hu
      (neg_le_neg (Nat.cast_le.mpr (QPConstEx.aT_strictMono.monotone (Nat.succ_le_succ hij))))) hW

theorem allowance (hW : 0 ≤ W) (j : ℕ) :
    (1+toll j) * (W+toll j*W) ≤ W+3*toll j*W := by
  obtain ⟨h0,h1⟩ := toll_bounds j
  have h : toll j * (toll j * W) ≤ toll j * W :=
    mul_le_of_le_one_left (mul_nonneg h0 hW) (by linarith)
  linarith

theorem reserve_four (hW : 0 ≤ W) (he : 0 < ε) (hu : ε ≤ 1/4) (j : ℕ) :
    4 * reserve W ε j ≤ reserve W ε (j+1) := by
  have h2 : 4 ≤ ε ^ (-(1:ℝ)) := by
    rw [Real.rpow_neg he.le,Real.rpow_one,← one_div,le_div_iff₀ he]
    linarith
  have ha : (QPConstEx.aT (j+1) : ℝ) + 1 ≤ QPConstEx.aT (j+1+1) := by exact_mod_cast QPConstEx.aT_lt_succ (j+1)
  unfold reserve
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_) hW
  rw [← Real.rpow_add he]
  exact Real.rpow_le_rpow_of_exponent_ge he (by linarith) (by linarith)

theorem high_room (hW : 0 ≤ W) (j : ℕ) : W / 2 + toll j * W ≤ W := by
  linarith only [hW,mul_le_mul_of_nonneg_right (toll_bounds j).2 hW]

theorem high_allowance (hW : 0 ≤ W) (j : ℕ) : (1+toll j) * (W/4) ≤ W/2 := by
  linarith only [hW,mul_le_mul_of_nonneg_right (toll_bounds j).2 hW]

theorem low_allowance (hW : 0 ≤ W) (j : ℕ) :
    (1+toll j) * (funds W j+toll j*W) ≤ funds W j+3*toll j*W := by
  have ht := (toll_bounds j).1
  have h := mul_le_mul_of_nonneg_left (fund_bounds hW j).2 ht
  linarith only [h,allowance hW j]

theorem low_room (hW : 0 ≤ W) (j : ℕ) :
    funds W j + 3*toll j*W + toll j*funds W (j+1) ≤ funds W (j+1) := by
  have h := mul_le_mul_of_nonneg_left (fund_bounds hW (j+1)).2 (toll_bounds j).1
  have he : funds W (j+1) = funds W j + 4*toll j*W := by unfold funds toll; rw [pow_succ]; ring
  linarith only [h,he]

end QADual

