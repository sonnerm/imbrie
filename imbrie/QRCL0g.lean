import imbrie.QRCL
import imbrie.QXFinal3

/-!
# QRCL0g: the clock-0 collar port at `F3g Crec` (item 11)

Port of `QUSw.opInLoc0_F3_of_chain` + `QRCol0.chain0_F3` to `F3g Crec`: `Cover0` from `cover0_of` and the
generic `chain0_of`; `a_1 = 40 < 72 = a_2` since `par = parT`.
-/

open scoped Classical

namespace QRCL

open MBL ImbrieModel
open QXFinal3

section Gen
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

omit [QRPC.Adm Crec] in
theorem a12_F3g (P : DisorderLaw) (q : Par) (γ : ℝ) (ω : Disorder) :
    ((F3g Crec P q).Pr γ ω).a 1 < ((F3g Crec P q).Pr γ ω).a 2 := by
  show QPConstEx.aT 1 < QPConstEx.aT 2
  decide

/-- **The clock-0 clause at `F3g Crec`.** -/
theorem collarOpIn0g (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) : CollarOpIn0g Crec P q par' γ := by
  intro L e n r hr y hy
  obtain ⟨ω, H, μ, j, hW⟩ := QPD7.rowWit_of_base hr
  have hQ := QUSw.hQ_of_rowBase'' hr
  have hC : QUSw.Chain0 (F3g Crec P q) par' γ L e ω μ H :=
    QRCol0.chain0_of _ par' γ L e ω μ H (by show 2 ≤ QPConstEx.aT 1; decide) (a12_F3g P q γ ω)
  exact QUSup.opInLoc0_of_cover hW _ y
    (QUSw.cover0_of (QUDRFin.legal_F3g P q hγ) hW hQ hC y) (a12_F3g P q γ _).le

end Gen
end QRCL
