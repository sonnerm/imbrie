import imbrie.QRM7W7XC
import imbrie.QPRun
import imbrie.QXFinal3
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPBXTCLinkF3

/-! # W7: `BudZspanR` at F3g from `W7OwnStop` alone

`SpineStmt` at F3g is unconditional (`QPBXTCCresFin.spine_F3g`, via `cresConst`), so the only open leaf of the
zero-span budget is `W7OwnStop`. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel QPRun QXFinal3

namespace QRM7
open QPBXTCCertYC QPBXTCCls QPClsWin QPBXTCLink
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem budZspanR_F3gO (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) (KA p' : ℝ)
    (ps : ZsO (F3g Crec P QUConst.qStar) γ)
    (hO : W7OwnStop (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (2 / 3)) :
    BudZspanR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPBXY.kTg Crec)
      (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ) ps) :=
  budZspanR_F3gX P hγ KA p' ps (QPBXTCCresFin.spine_F3g hγ) hO

end QRM7
