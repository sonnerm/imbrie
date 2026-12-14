import imbrie.QPBXTCLinkF3
import imbrie.QPClsWin
import imbrie.QPT2CatCode
import imbrie.QRClsKP
import imbrie.QRGeoKP
import imbrie.QRTagSum
import imbrie.QXFinal3

/-! # QRTagSumKP · the class producer without the `TagSumW` hypothesis

Log: `QR_TAGSUM_log.md`. New file; nothing existing edited.

`clsSlotsg_KP_of_budgets` is `QRClsKP.clsSlotsg_KP` with the hypothesis `tags : TagSumW …` removed: it is
produced from the class budgets (`clsBudgetsW_KP`) by `QRTagSum.tagSumW_of_budgets`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

open ImbrieModel QPT2Cat QPBXTC QXFinal3

namespace QRTagSum

open QPClsWin QPBXTCLink QRGeoKP QRClsKP

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- `TagSumW` at the frozen instance `(KA, p', zs, ps) = (320000, 23/20, zsQ₀, psProj)` from `RootIvStmt` and
`TailBridgeStmt` (through `clsBudgetsW_KP`). -/
theorem tagSumW_KP (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (hB : 21 ≤ Crec.Bsh) (ι : T2Class → KRow → PX.FH.BirthRec → Prop)
    (hI : QRM7.RootIvStmt (F3g Crec P QUConst.qStar) γ)
    (hT : QRM7.TailBridgeStmt (F3g Crec P QUConst.qStar) γ
      (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QRL6V2.zsQ₀ Crec P γ)) :
    QRYC.TagSumW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (T3g Crec P QUConst.qStar) (geoIP (F3g Crec P QUConst.qStar) γ ι) (QPBXY.kTg Crec)
      (prPaper 320000 (23 / 20)) (QRL6V2.zsQ₀ Crec P γ) (QRM7.psProj (F3g Crec P QUConst.qStar) γ) :=
  tagSumW_of_budgets (by norm_num [QUConst.qStar]) hγ (by norm_num [prPaper]) (clsBudgetsW_KP P hγ hB hI hT)

/-- **The `cls` field at `geoIP`, without `TagSumW`**: `clsSlotsg_KP` with its `tags` hypothesis discharged. -/
theorem clsSlotsg_KP_of_budgets (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (hB : 21 ≤ Crec.Bsh) (ι : T2Class → KRow → PX.FH.BirthRec → Prop)
    (hI : QRM7.RootIvStmt (F3g Crec P QUConst.qStar) γ)
    (hT : QRM7.TailBridgeStmt (F3g Crec P QUConst.qStar) γ
      (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QRL6V2.zsQ₀ Crec P γ)) :
    QRYC.ClsSlotsg Crec P γ (geoIP (F3g Crec P QUConst.qStar) γ ι) :=
  clsSlotsg_KP P hγ hB ι hI hT (tagSumW_KP P hγ hB ι hI hT)

end QRTagSum
