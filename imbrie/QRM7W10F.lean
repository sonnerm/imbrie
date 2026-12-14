import imbrie.QPBXTCCertYC
import imbrie.QPBXTCLinkF3
import imbrie.QPClsWin
import imbrie.QRM7W10D
import imbrie.QXFinal3

/-! # QRM7W10F · M7 W10 `BudShortR` at F3g after repair (R): final

Log: `QR_M7_CORESR_log.md`. New file. `w10_budShortR_F3g` = `w10_budShortR_of_charge` (`QRM7W10`) with the
charging `W10ChargeR` proved (`QRM7W10D.w10_charge_F3g`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel QXFinal3

namespace QRM7

open QPBXTCCertYC QPBXTCLink QPClsWin

/-- **W10 (proved): the short budget at F3g, `(zsQ₀, psProj)`, after repair (R).** Total short grade
`≤ 21 n ≤ B_sh n`. -/
theorem w10_budShortR_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ KA p' : ℝ}
    (hγ : (F3g Crec P QUConst.qStar).InRange γ) (hK1 : 216 ≤ KA) (hK2 : KA ≤ 331000) (hp0 : 0 ≤ p')
    (hp : p' ≤ 6 / 5) (hB : 21 ≤ Crec.Bsh) :
    BudShortR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QPBXY.kTg Crec)
      (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ)
        (psProj (F3g Crec P QUConst.qStar) γ)) :=
  w10_budShortR_of_charge hγ (by linarith) hK2 hp hB (w10_charge_F3g hγ hK1 hK2 hp0)

end QRM7
