import imbrie.QXFinal3

/-! # QUDRFin · `LegalRunHyp` at FIN3's families `F3` and `F3g`

Round QA against upstream, prefix `QUDR` (goal 13). Log: `QU_DR_log.md`.

* `legal_F3`: `LegalRunHyp` at `F3 P q` in the range (`QXFinal.legal_X`).
* `legal_F3g`: generic version at a constant record `F3g Crec P q`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel QXFinal3

namespace QUDRFin

/-- `LegalRunHyp` at `F3 P q` for `γ` in the range. -/
theorem legal_F3 (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) :
    PX.FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) 1 QPConstEx.θT (19 / 20)
      QPConstEx.KT :=
  QXFinal.legal_X P.densityBound hγ

end QUDRFin

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QUDRFin
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem legal_F3g (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) :
    PX.FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) 1 QPConstEx.θT
      (19 / 20) QPConstEx.KT :=
  QXFinal.legal_X P.densityBound hγ

end QUDRFin
