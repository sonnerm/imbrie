import imbrie.QAEncoderWidth
import imbrie.QAGaugeGateNear
import imbrie.QAGaugeGateStockAt

/-! # The same local stock pays the width and the historical gates -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open QAGauge.Triangle

namespace QAShell

variable {n L : ℕ} {W ε u : ℝ} {α : Type} {S : Finset α} {φ : α → Fin L → ℝ}
    {dv : α → ℝ} {s : Fin L}

theorem localMove_stock (hε : 0 < ε) (hu : ε ≤ 1) (hW : 1 ≤ W)
    (hd : ∀ c, 0 ≤ dv c) :
    localMove S φ dv s n ≤ stockAt W ε u S φ dv n s := by
  refine Finset.sum_le_sum fun c _ => ?_
  split_ifs with hc
  · apply le_mul_of_one_le_left (hd c)
    simp only [offset,ite_eq_left hc,QPS2.env,Nat.cast_zero,max_self,mul_zero,Real.rpow_zero,mul_one]
    exact one_le_mul_of_one_le_of_one_le hW ((stock_one hε hu n).trans (le_abs_self _))
  · exact mul_nonneg (QPS2.env_nonneg (zero_le_one.trans hW) hε.le _ _ _ _) (hd c)

end QAShell
