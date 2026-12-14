import imbrie.QAGaugeWindowCrowded
import imbrie.QAGaugeWindowStart

/-! # Small-parameter margin for geometric rows -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAGauge

variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {γ : ℝ}

local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ

theorem small_geo (hγ : (F₀).InRange γ) :
    ε₀ ≤ 1 / 4 ∧ radiusFloor ε₀ ≤ QPConstEx.τT P.densityBound := by
  obtain ⟨hε,hb⟩ := QPConstEx.eps_of_inRange (QPConstEx.inRange_of_c hγ)
  have hu := hb.le.trans ((QPConstEx.εb_le_half _).trans (by norm_num : (1:ℝ)/2 ≤ 1))
  have ht := QPConstEx.τT_pos P.densityBound
  have h1 := (prefix_margin hε hu ht (hb.le.trans (QPConstEx.εb_le_ePre _))).trans
    (mul_le_of_le_one_right ht.le (Real.rpow_le_one hε.le hu QPConstEx.κT_pos.le))
  refine ⟨by linarith [QPConstEx.τT_le_one P.densityBound],?_⟩
  have h2 := Real.rpow_le_rpow_of_exponent_ge hε hu (by norm_num : (1:ℝ) ≤ 212497/15000)
  rw [Real.rpow_one] at h2
  exact h2.trans (by linarith only [hε,h1])

end QAGauge
