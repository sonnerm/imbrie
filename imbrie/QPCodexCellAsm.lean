import imbrie.QPCodexCellAsmFlow
import imbrie.QPCodexCellAsmWeight
import imbrie.QPCodexLedgerF3
import imbrie.QPMergeTop
import imbrie.QPRun
import imbrie.QXFinal3
import imbrie.QPT2CatCode
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTCLinkFin
import imbrie.QPGateCAsm
import imbrie.QPGateCTop
import imbrie.QPSpineSel
import imbrie.QPBXTCCertPL
import imbrie.QPCodexCellRuleRun
import imbrie.QPCodexCellRule

/-! # The QA reduction at qStar with the physical third encoder

There are three open encoder estimates, each at the reference cut and reference
row rule. The Type II expansion itself uses the rows chosen on the gap domain.
The selection and Type I hypotheses below are those of the existing reductions. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QXFinal3 QPT2Cat QPBXTC
open QPBXTCLink QPGateC QPMerge QPSpine QPBXTCCertP
open QPCodex.CellRule

namespace QPCodex.CellAsm

variable (P : DisorderLaw)
local notation "F" => F3 P QUConst.qStar
local notation "T2" => T3 P QUConst.qStar
local notation "c" => cBX QUConst.qStar

/-- The selected third encoder supplies the Type II expansion on the gap domain. -/
theorem bx_of_flow {γ : ℝ} (hγ : (F).InRange γ)
    (hf : FlowBC (toLExpF3 (YRuleF3COG (P := P) (q := QUConst.qStar) γ)) c)
    (hSel : SelCertGStmt F γ (cutYO F γ (2 / 3)) T2 QPBXY.kT) : BXTheoremG T2 F γ c := by
  let Y := YRuleF3COG (P := P) (q := QUConst.qStar) γ
  have hsel := rows_dr_of_selCxG _ _ _ _ _ (sel_of_splitCxG _ _ _ _ _ (rowsAll_F3O γ hγ)
    (drSel_F3OG hγ (QPBXTCCresFin.spine_F3 hγ) (QPBXTCCresFin.coinc_F3 hγ _) hSel))
  refine bx_of_piecesCG (X := toLExpF3 Y) (fun L ω j i t => sumBC_yrule Y L ω j i t)
    (fiber_at_qStar hγ) (countBC_of_code QPBXM4C.hCodeCount hf
      (fun L ω j i t => ⟨pivRC Y L ω j i t, fun _ => rfl⟩)
      (fun _ _ _ _ _ _ => wordFlow_toTermF3 _ _ _ _ _ _ _) (QPBXW3.grade_one_F3 hγ)
      (QUConst.condQ_qStar P).flow_nonneg (QUConst.condQ_qStar P).asm_row)
    (rowsF3_of_rows hsel.1) (pivots T2 Y) (dr_of_reference hsel.2) hf ?_ ?_
  · show (0 : ℝ) ≤ QPConstEx.CET2
    norm_num [QPConstEx.CET2]
  · show (0 : ℝ) ≤ QPConstEx.VT2
    norm_num [QPConstEx.VT2]

/-- The bound by three and the two guide estimates give the Type II expansion. -/
theorem bx_at_qStar {γ : ℝ} (hγ : (F).InRange γ)
    (hd : MultiplicityBound P QUConst.qStar γ 3) (hb : TwiceBitsBound P QUConst.qStar γ 49849) (hw : LabelBound P QUConst.qStar γ 35000)
    (hSel : SelCertGStmt F γ (cutYO F γ (2 / 3)) T2 QPBXY.kT) : BXTheoremG T2 F γ c :=
  bx_of_flow P hγ (flow_of_run hγ hd hb hw) hSel

/-- At the selection-certificate interface, the three estimates suffice with Dan's four fields. -/
theorem qaStatement_of_selCert
    (hd : ∀ γ, (F).InRange γ → MultiplicityBound P QUConst.qStar γ 3)
    (hb : ∀ γ, (F).InRange γ → TwiceBitsBound P QUConst.qStar γ 49849)
    (hw : ∀ γ, (F).InRange γ → LabelBound P QUConst.qStar γ 35000)
    (hSel : ∀ γ, (F).InRange γ → SelCertGStmt F γ (cutYO F γ (2 / 3)) T2 QPBXY.kT)
    (hD : DanFieldsQ P) : ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3CertG P (remaining3CertG_at (QUConst.condQ_qStar P).S_pos
    QPMRStar.parBorel_qStar (danFieldsAt_qStar hD)
    (fun γ hγ => bx_at_qStar P hγ (hd γ hγ) (hb γ hγ) (hw γ hγ) (hSel γ hγ)))

/-- The endpoint with the original merge selection hypotheses. -/
theorem qaStatement_merge
    (hd : ∀ γ, (F).InRange γ → MultiplicityBound P QUConst.qStar γ 3)
    (hb : ∀ γ, (F).InRange γ → TwiceBitsBound P QUConst.qStar γ 49849)
    (hw : ∀ γ, (F).InRange γ → LabelBound P QUConst.qStar γ 35000)
    (hSel : ∀ γ, (F).InRange γ → SelInputsCls P γ)
    (hD : DanFieldsQ P) : ImbrieModel.QAStatement P :=
  qaStatement_of_selCert P hd hb hw (fun γ hγ => selCertG_cls P hγ (hSel γ hγ)) hD

/-- The endpoint with the original spine selection, geometry and Type I hypotheses. -/
theorem qaStatement_spineI (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (hd : ∀ γ, (F).InRange γ → MultiplicityBound P QUConst.qStar γ 3)
    (hb : ∀ γ, (F).InRange γ → TwiceBitsBound P QUConst.qStar γ 49849)
    (hw : ∀ γ, (F).InRange γ → LabelBound P QUConst.qStar γ 35000)
    (hCls : ∀ γ, (F).InRange γ → ClsInputsW P γ (geoI F γ (ι γ)))
    (hI : ∀ γ, (F).InRange γ → YInertR F γ (cutYO F γ (2 / 3)) (geoI F γ (ι γ)))
    (hGeo : ∀ γ (hγ : (F).InRange γ), GeoOpenR P (geoI F γ (ι γ)) hγ (ledSp P γ))
    (hD : DanFieldsQ P) : ImbrieModel.QAStatement P :=
  qaStatement_of_selCert P hd hb hw (fun γ hγ =>
    selCertG_spineI P hγ (ι γ) (QPCodex.ledgOK_sp P hγ) (hCls γ hγ) (hI γ hγ) (hGeo γ hγ)) hD

end QPCodex.CellAsm
