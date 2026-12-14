import imbrie.QAExact
import imbrie.QAGaugeBudget

/-! # Ledger ranges at the constants of the exact assembly -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAGauge

local notation "C₀" => QRPC.ConstRec.new
local notation "q₀" => QUConst.qStar
local notation "F₀" => (fun P => QXFinal3.F3g C₀ P q₀)

theorem ledger_ranges (P : DisorderLaw) {γ : ℝ} (hγ : (F₀ P).InRange γ) :
    Ranges (QAExact.ledger P γ) (QUFin.Csg C₀ hγ) 2 ((F₀ P).P γ).ε := by
  obtain ⟨hok,he,hl,hp,hr,hη,hd,-⟩ := QAExact.ledger_spec P γ hγ
  refine ⟨hok,he,?_,hl,hp,hr,hη,?_⟩
  · have hεb : ((F₀ P).P γ).ε ≤ QPConstEx.εb P.densityBound :=
      (QPConstEx.eps_of_inRange (QXFinal.inRange_T hγ)).2.le
    exact hεb.trans ((QPConstEx.εb_le_δT _).trans (QPConstEx.δT_le_θT.trans QPConstEx.θT_le_small))
  · refine le_trans ?_ hd
    have h0 := Real.rpow_nonneg hok.eps_pos.le (3/5 : ℝ)
    have h1 := Real.rpow_lt_one hok.eps_pos.le hok.eps_lt (by norm_num : (0 : ℝ) < 3/5)
    rw [le_div_iff₀ (by linarith)]
    linarith

end QAGauge
