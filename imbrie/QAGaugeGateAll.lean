import imbrie.QAGaugeGateUniform
import imbrie.QFEgTh

/-! # Lower-bound comparison for the actual Type II row -/

set_option autoImplicit false
noncomputable section

namespace QAGauge.Triangle

variable {Crec : QRPC.ConstRec} {P : ImbrieModel.DisorderLaw} {γ : ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ

theorem lower_eq :
    QFEgTh.g0 F₀ γ = lower P.densityBound ε₀ := by
  funext d
  change min (QPConstEx.τT P.densityBound) 1 * ε₀ ^ (QPConstEx.κBT * (QPConstEx.aT (d.1 + 1) : ℝ)) / 2 = _
  rw [min_eq_left (QPConstEx.τT_le_one P.densityBound)]
  rfl

end QAGauge.Triangle
