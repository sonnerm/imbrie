import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPBXTCLinkF3
import imbrie.QPClsWin
import imbrie.QRM7W11
import imbrie.QRM7W11B
import imbrie.QRM7W2
import imbrie.QXFinal3

/-! # QRM7W11C: `GradeTagsStmt` and `W11Range` at `F3g`, and the combined `w11_budPstarR_F3g`

New file; no existing file edited.

* `gradeTagsStmt_F3g : GradeTagsStmt Crec P q γ` is exactly `QRM7.grade_tags_F3g` (W2); no hypothesis.
* `w11Range_F3g : W11Range (F3g …) γ cut`, unconditional (`W11Range` is now the footprint clause only,
  clip-to-Λ): footprint sites of tagged nodes are `< L`: every node of a labeled term is `sinfo … i t` (`clt_root`), whose windows are `ivOf` of a
  `Finset (Fin L)` (hull, so `hi < L`) or `[0,0]` for the empty set, and `0 < L` follows from `HardIn`
  (part of `CapFail`).
* `w11_budPstarR_F3g`: `w11_budPstarR` with `hG`, `hR` discharged; the only hypothesis left is `hPP`
  (W4). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel QXFinal3

namespace QRM7

open QPBXTCCertYC QPBXTCCls QPClsWin QPBXTCLink

section W11C
variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

theorem gradeTagsStmt_F3g : GradeTagsStmt Crec P q γ :=
  fun _ _ _ _ _ hf cut plusAt val τ hτ p hp => grade_tags_F3g hf cut plusAt val τ hτ p hp

end W11C

section Consumer
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **M7 W11, `P_*` budget at `F3g`**: `w11_budPstarR` with `GradeTagsStmt` (W2) and `W11Range` discharged.
Remaining: `hPP` (W4, proved elsewhere as `PointPlyStmtV2`) only. -/
theorem w11_budPstarR_F3g (P : DisorderLaw) (γ : ℝ) (KA p' : ℝ) (ps : ZsO (F3g Crec P QUConst.qStar) γ)
    (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (hPP : QRL6V2.PointPlyStmtV2 Crec P γ) :
    BudPstarR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QPBXY.kTg Crec)
      (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ) ps) :=
  w11_budPstarR P γ KA p' ps hγ hPP gradeTagsStmt_F3g (w11InsideStop_zsQ₀ hγ _) (w11Range_F3g _)

end Consumer

end QRM7
