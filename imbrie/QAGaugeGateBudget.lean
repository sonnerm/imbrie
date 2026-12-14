import imbrie.QAGaugeCarrySmall
import imbrie.QAGaugeG6
import imbrie.QPConstExGeom
import imbrie.QPConstExRule

/-! # Explicit constants for the split and word costs at all clocks -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open QPConstEx

namespace QAGauge.Triangle

def toll (j : ℕ) : ℝ := (1/16) * (1/2)^j

def funds (W : ℝ) (j : ℕ) : ℝ := W * (1 - (1/2)*(1/2)^j)

variable {j : ℕ} {W ε : ℝ}

theorem fund_bounds (hW : 0 ≤ W) (j : ℕ) : W / 2 ≤ funds W j ∧ funds W j ≤ W := by
  have h : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h0 : 0 ≤ (1/2:ℝ)^j := by positivity
  unfold funds
  constructor
  · rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith only [h]) hW
  · exact mul_le_of_le_one_right hW (by linarith only [h0])

theorem raw_factor_small (hε : 0 < ε) (hs : ε ≤ δT) : rawFactor CresT * ε ≤ 10 := by
  have hd := Track.Dcost_le hs
  have hg : rawFactor CresT ≤ 10 * Track.Dcost := by
    unfold rawFactor Track.Dcost
    nlinarith [QPConstExCI.one_le_DsT,CresT_ge_two]
  linarith only [hd,mul_le_mul_of_nonneg_right hg hε.le]

theorem toll_reserve (hε : 0 < ε) (hs : ε ≤ δT) (hW : 0 ≤ W) (j : ℕ) :
    366 * (1 + 4 * 32) * W * rawFactor CresT * (2*ε)^((j+1)+1) ≤ toll j * W := by
  have h1 := hs.trans (δT_le_θT.trans θT_le_small)
  have h0 : 0 ≤ rawFactor CresT := by unfold rawFactor; linarith [CresT_ge_two]
  have h2 : 366 * (1 + 4 * 32) * rawFactor CresT * (2*ε)^2 ≤ (1:ℝ)/16 := by
    linarith only [h1,mul_le_mul_of_nonneg_right (raw_factor_small hε hs) hε.le]
  have h3 : (2*ε)^j ≤ (1/2:ℝ)^j := pow_le_pow_left₀ (by positivity) (by linarith) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 (by positivity) (by norm_num)) hW)
  exact le_of_eq (by rw [pow_succ,pow_succ]; ring)

theorem clock_room (j : ℕ) : j+1 < aT (j+1) := by
  induction j with
  | zero => exact lt_of_lt_of_le (by decide) (aT_ge 0)
  | succ j ih => exact lt_of_le_of_lt ih (aT_lt_succ _)

end QAGauge.Triangle
