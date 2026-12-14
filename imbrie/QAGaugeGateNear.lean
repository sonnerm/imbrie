import imbrie.QAGaugeGateStock

/-! # Lower bound on the stock factor -/

set_option autoImplicit false
noncomputable section

namespace QAGauge.Triangle

variable {ε : ℝ}

theorem stock_one (hε : 0 < ε) (hu : ε ≤ 1) (n : ℕ) : 1 ≤ stockBound ε n := by
  refine one_le_mul_of_one_le_of_one_le (by unfold rawFactor; linarith [QPConstEx.CresT_ge_two]) ?_
  exact (Real.rpow_zero ε).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_ge hε hu (by simp))

end QAGauge.Triangle
