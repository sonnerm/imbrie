import imbrie.QAGaugeSafeBX
import imbrie.QAEncoderFlatBudget
import imbrie.QAEncoderFlatExpand
import imbrie.QAEncoderFlatHard

/-! # The packed code with the protected selection rule -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel QAEncoder.Flat

namespace QAGauge.BoxSafe

section Pieces
variable {F : QPRun.RuleFam} {γ : ℝ} {Y : QPBXTC.YRuleC F γ} (pw : QREBRot.Wr) (hWr : QREBRotC.WrOK pw)
include hWr
theorem dr_of_referenceMBox {T2 : QPT2Cat.T2Par} (h : DRStmtCGF T2 Y) : DRBCGF T2 (expansion pw Y) := by
  intro L ω j i t hf τ hτ
  let T := (QPBXTC.toLExpC Y).code L ω j i t τ
  let T' := (expansion pw Y).code L ω j i t τ
  refine drPermGF T2 F γ L _ _ (QPT2Cat.toClass (QPBX.recSt F γ L ω j i T))
    (QPT2Cat.toClass (QPBX.recSt F γ L ω j i T')) ?_ ?_ ?_ (keptRows_perm_M pw hWr Y hτ).symm
    (h L ω j i t hf τ hτ)
  · change (QPBX.recSt _ _ _ _ _ _ T).mask = (QPBX.recSt _ _ _ _ _ _ T').mask
    rw [QUBxRowsRef.recSt_mask, QUBxRowsRef.recSt_mask]
  · change (QPBX.recSt _ _ _ _ _ _ T).hist = (QPBX.recSt _ _ _ _ _ _ T').hist
    rw [QUBxRowsRef.recSt_hist, QUBxRowsRef.recSt_hist]
  · change (QPBX.recSt _ _ _ _ _ _ T).piv = (QPBX.recSt _ _ _ _ _ _ T').piv
    rw [QUBxRowsRef.recSt_piv, QUBxRowsRef.recSt_piv]
    rfl

end Pieces

section G
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem fiber_at_qStarMgBox {P : DisorderLaw} {γ : ℝ}
    (pw : QREBRot.Wr) (hWr : QREBRotC.WrOK pw) (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) :
    QPBXTC.FiberBC (expansion pw (YRuleF3COGgF (Crec := Crec) (P := P) (q := QUConst.qStar) γ)) (QXFinal3.cBXg Crec QUConst.qStar) := by
  have hε := QXFinal.eps_X hγ
  exact fiber_of_physical_weightsM pw hWr QPBXTCStruct.Kst_nonneg
    (QPBXTCStruct.struct_ruleg P _ γ hγ _)
    (kept_F3OGgF hγ) (QPBXF.weight0_ofCut (yRuleF3COGgF_cut (Crec := Crec) γ)
      (QPBXTCWeightCore.weight0_F3Og γ hγ (QPBXTCCresFin.spine_F3g hγ) (QPBXTCCresFin.coinc_F3g hγ _)
        QPBXTCWeightEq.wNEq (QPBXTCWeightLeaf.resOneCell_F3g hγ) (QPBXTCWeightLeaf.prefixSharp_F3g hγ)))
    (budget_YRuleYCxGF _ _ _ _ _ (by show (0 : ℝ) ≤ Crec.CE; exact QRPC.Adm.CE_nonneg)
      (by show (0 : ℝ) ≤ QPConstEx.VT2; norm_num [QPConstEx.VT2]))
    (QPBXTCWeightCore.cw_le_16.trans (by show (16 : ℝ) ≤ QPConstEx.CT2 / 2; norm_num [QPConstEx.CT2]))
    QPBXY.rho_row hε.1 hε.2 (QPConstEx.τT_pos _) (QPConstEx.τT_le_one _) QPConstEx.κT_pos.le

section BXg
variable (P : DisorderLaw)
local notation "F" => (QXFinal3.F3g Crec) P QUConst.qStar
local notation "T2" => (QXFinal3.T3g Crec) P QUConst.qStar
local notation "c" => (QXFinal3.cBXg Crec) QUConst.qStar

theorem bx_of_flowBox {γ : ℝ} (pw : QREBRot.Wr) (hWr : QREBRotC.WrOK pw)
    (hγ : (F).InRange γ)
    (hf : QPBXTC.FlowBC (expansion pw (YRuleF3COGgF (Crec := Crec) (P := P) (q := QUConst.qStar) γ)) c)
    (hSel : Selection F γ (QPBXTCLink.cutYO F γ (2 / 3)) T2 (QPBXY.kTg Crec)) : BXTheoremGF T2 F γ c := by
  let Y := YRuleF3COGgF (Crec := Crec) (P := P) (q := QUConst.qStar) γ
  have hsel := rows_dr_of_selCxGF _ _ _ _ _ (sel_of_splitCxGF _ _ _ _ _ (QPBXTCLink.rowsAll_F3Og γ hγ)
    (drSel_F3OGgF hγ (QPBXTCCresFin.spine_F3g hγ) (QPBXTCCresFin.coinc_F3g hγ _) hSel))
  refine bx_of_piecesCGF (X := expansion pw Y) (fun L ω j i t => QPBXTC.sumBC_yrule Y L ω j i t)
    (fiber_at_qStarMgBox pw hWr hγ) (QPBXTC.countBC_of_code QPBXM4C.hCodeCount hf
      (fun L ω j i t => ⟨QPBXTC.pivRC Y L ω j i t, fun _ => rfl⟩)
      (fun L ω j i t τ => wordFlow_M pw hWr Y L ω j i t τ) (QPBXW3.grade_one_F3g hγ)
      (QUConst.condQ_qStarg (Crec := Crec) P).flow_nonneg (QUConst.condQ_qStarg (Crec := Crec) P).asm_row)
    (rowsM_of_rows pw hWr hsel.1) (pivotsM pw hWr T2 Y) (dr_of_referenceMBox pw hWr hsel.2) hf ?_ ?_
  · show (0 : ℝ) ≤ Crec.CE
    exact QRPC.Adm.CE_nonneg
  · show (0 : ℝ) ≤ QPConstEx.VT2
    norm_num [QPConstEx.VT2]

end BXg

end G
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F" => (QXFinal3.F3g Crec) P QUConst.qStar
local notation "T2" => (QXFinal3.T3g Crec) P QUConst.qStar
local notation "Yref" => QPBXTCLink.YRuleF3COg Crec (P := P) (q := QUConst.qStar) γ
local notation "Ysel" => YRuleF3COGgF (Crec := Crec) (P := P) (q := QUConst.qStar) γ

theorem flowBox (hγ : (F).InRange γ) :
    QPBXTC.FlowBC (expansion QREBRot.chainP Ysel) (QXFinal3.cBXg Crec QUConst.qStar) := by
  intro L ω j i t hf τ hτ
  let n := QPT2Cover.grade F γ ω L j i
  let T := (expansion QREBRot.chainP Ysel).code L ω j i t τ
  have hcut := yRuleF3COGgF_cut (Crec := Crec) (P := P) (q := QUConst.qStar) γ
  have href : τ ∈ QPBXTC.ltsC (QPBXTC.toLExpC Yref) L ω j i t := by
    have h := QPCodex.CellAsm.survivors_of_cut Yref L ω j i t Ysel hcut
    rw [QPCodex.CellRule.ltsC_F3, QPCodex.CellRule.ltsC_F3] at h
    rw [survivors QREBRot.chainP] at hτ
    rw [← h]
    exact hτ
  let keep := fun (σ : QPBXT.SInfo L) (_ : QPT2Cat.KRow) => (Ysel).keep L ω j i t τ σ
  let c := CD.lo (QPT2Cover.key F γ ω L j i)+1
  let piv := QPBXTC.pivRC Ysel L ω j i t
  have hop : (QPT2Code.compile T.flow).length ≤ 20000 * n :=
    ops hγ hf href (QPBXT.plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep c piv
  have hbit : ((QPT2Code.compile T.flow).map QPT2Code.fbits).sum ≤ 50000 * n :=
    (QREBRotC.bitsQC_le_allRows (QREBRotCW2.costEq QREBAnc.flLocal QREBAnc.spineReorder)
      (QREBRotCW2.bitsCEq QREBAnc.flLocal QREBAnc.spineReorder) (cells τ)
      (QPBXT.plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep c piv (fun _ => false)
      (slim τ).toL).trans (all_rows hγ hf href)
  have hwin : ((QPT2Code.compile T.flow).map QPT2Code.wlen).sum ≤ 70000 * n :=
    labels hγ hf href (QPT2RL.actRow F γ L ω) keep c piv
  obtain ⟨hcO, hcB, hcW⟩ := (QUConst.condQ_qStarg (Crec := Crec) P).flow_eq
  change ((QPT2Code.compile T.flow).length : ℝ) ≤ QUConst.qStar.cO * n ∧
    (((QPT2Code.compile T.flow).map QPT2Code.fbits).sum : ℝ) ≤ QUConst.qStar.cB * n ∧
    (((QPT2Code.compile T.flow).map QPT2Code.wlen).sum : ℝ) ≤ QUConst.qStar.cW * n
  rw [hcO, hcB, hcW]
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast hop
  · exact_mod_cast hbit
  · exact_mod_cast hwin

theorem bx (hγ : (F).InRange γ)
    (hSel : Selection F γ (QPBXTCLink.cutYO F γ (2 / 3)) T2 (QPBXY.kTg Crec)) :
    BXTheoremGF T2 F γ (QXFinal3.cBXg Crec QUConst.qStar) :=
  bx_of_flowBox P QREBRot.chainP QREBRotC.wrOK_chain hγ (flowBox hγ) hSel

end QAGauge.BoxSafe
