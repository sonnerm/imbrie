import imbrie.QR3PEncA
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXEncF
import imbrie.QPGateCAsm
import imbrie.QPGateCBX
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTCLinkFin
import imbrie.QXFinal3
import imbrie.QPCodexCellRule
import imbrie.QPCodexGuideRows
import imbrie.QPBXFlowBits
import imbrie.QREBRot
import imbrie.QREBAnc
import imbrie.QREBRotCAsm
import imbrie.QREBRotCAsm2

/-! # QR3PEncB · the merged encoder generic in a cell map: Type II expansion and numeric bits

Copy of `QREBRotCQA2` (`fiber_at_qStarPCg`, `bx_of_flowPCg`) and `QREBRotCNum` (`allRowBitsQC`, `hardBitsQC`,
`allRowBitsQC_eq`, `term_writtenBits_le_chain`, `win_chain_lab`) along a cell map `cm`; the guide, the M5
parts, the anchor moves and the chain bits are those of the all-rows guide restricted to `cm`. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPT2Cat QPT2Cover QPT2Code QPBXT QPBXTC CLEx
open QPBXEncF QPGateC QPBXTCLink QXFinal3
open QPCodex.CellRule QPBXFlowBits

namespace QR3P.Gen
open QREBRot QREBAnc QREBRotC

section G
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem fiber_at_qStarMg {P : DisorderLaw} {γ : ℝ} (cm : CellMap ((F3g Crec) P QUConst.qStar) γ)
    (pw : Wr) (hWr : WrOK pw) (hinv : CellInv cm) (hγ : (F3g Crec P QUConst.qStar).InRange γ) :
    FiberBC (toLExpM cm pw (YRuleF3COGg Crec (P := P) (q := QUConst.qStar) γ)) (cBXg Crec QUConst.qStar) := by
  have hε := QXFinal.eps_X hγ
  exact fiber_of_physical_weightsM cm pw hWr hinv QPBXTCStruct.Kst_nonneg
    (QPBXTCStruct.struct_ruleg P _ γ hγ _)
    (kept_F3OGg hγ) (QPBXF.weight0_ofCut (yRuleF3COG_cutg (Crec := Crec) γ)
      (QPBXTCWeightCore.weight0_F3Og γ hγ (QPBXTCCresFin.spine_F3g hγ) (QPBXTCCresFin.coinc_F3g hγ _)
        QPBXTCWeightEq.wNEq (QPBXTCWeightLeaf.resOneCell_F3g hγ) (QPBXTCWeightLeaf.prefixSharp_F3g hγ)))
    (budget_YRuleYCxG _ _ _ _ _ (by show (0 : ℝ) ≤ Crec.CE; exact QRPC.Adm.CE_nonneg)
      (by show (0 : ℝ) ≤ QPConstEx.VT2; norm_num [QPConstEx.VT2]))
    (QPBXTCWeightCore.cw_le_16.trans (by show (16 : ℝ) ≤ QPConstEx.CT2 / 2; norm_num [QPConstEx.CT2]))
    QPBXY.rho_row hε.1 hε.2 (QPConstEx.τT_pos _) (QPConstEx.τT_le_one _) QPConstEx.κT_pos.le

section BXg
variable (P : DisorderLaw)
local notation "F" => (F3g Crec) P QUConst.qStar
local notation "T2" => (T3g Crec) P QUConst.qStar
local notation "c" => (cBXg Crec) QUConst.qStar

/-- The merged selected encoder along `cm` supplies the Type II expansion on the gap domain. -/
theorem bx_of_flowMg {γ : ℝ} (cm : CellMap F γ) (pw : Wr) (hWr : WrOK pw) (hinv : CellInv cm)
    (hγ : (F).InRange γ)
    (hf : FlowBC (toLExpM cm pw (YRuleF3COGg Crec (P := P) (q := QUConst.qStar) γ)) c)
    (hSel : SelCertGStmt F γ (cutYO F γ (2 / 3)) T2 (QPBXY.kTg Crec)) : BXTheoremG T2 F γ c := by
  let Y := YRuleF3COGg Crec (P := P) (q := QUConst.qStar) γ
  have hsel := rows_dr_of_selCxG _ _ _ _ _ (sel_of_splitCxG _ _ _ _ _ (rowsAll_F3Og γ hγ)
    (drSel_F3OGg hγ (QPBXTCCresFin.spine_F3g hγ) (QPBXTCCresFin.coinc_F3g hγ _) hSel))
  refine bx_of_piecesCG (X := toLExpM cm pw Y) (fun L ω j i t => sumBC_yrule Y L ω j i t)
    (fiber_at_qStarMg cm pw hWr hinv hγ) (countBC_of_code QPBXM4C.hCodeCount hf
      (fun L ω j i t => ⟨pivRC Y L ω j i t, fun _ => rfl⟩)
      (fun L ω j i t τ => wordFlow_M cm pw hWr Y L ω j i t τ) (QPBXW3.grade_one_F3g hγ)
      (QUConst.condQ_qStarg (Crec := Crec) P).flow_nonneg (QUConst.condQ_qStarg (Crec := Crec) P).asm_row)
    (rowsM_of_rows cm pw hWr hsel.1) (pivotsM cm pw hWr T2 Y) (dr_of_referenceM cm pw hWr hsel.2) hf ?_ ?_
  · show (0 : ℝ) ≤ Crec.CE
    exact QRPC.Adm.CE_nonneg
  · show (0 : ℝ) ≤ QPConstEx.VT2
    norm_num [QPConstEx.VT2]

end BXg

end G

/-! ## Numeric bits along a cell map -/

section Term
variable {F : RuleFam} {γ : ℝ} (cm : CellMap F γ) (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L)
local notation "cellsY" => cm L ω j i t (Y.cut L ω j i t) τ
local notation "cursor" => (CD.lo (key F γ ω L j i) + 1)

/-- The label functional (minimum first-pass window) along `cm`. -/
def termLabelsM : ℕ :=
  labF3 cellsY (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
    (fun (σ : SInfo L) (_ : KRow) => Y.keep L ω j i t τ σ) cursor (toL τ)

theorem termLabelsM_of_cut (Y' : YRuleC F γ) (he : Y'.cut = Y.cut) :
    termLabelsM cm Y' L ω j i t τ = termLabelsM cm Y L ω j i t τ := by
  unfold termLabelsM
  rw [he]
  exact labF3_rows_eq _ _ _ _ _ _ _ _

/-- The all-rows numeric cost of the old rule-3 code along `cm`. -/
def allRowBitsM : ℕ :=
  ((compile (toTermF3 cellsY (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    cursor (fun _ => false) (toL τ)).flow).map fbits).sum

/-- The all-rows numeric cost of the restricted-contact code along `cm`. -/
def allRowBitsCM : ℕ :=
  ((compile (toTermF3C cellsY (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    cursor (fun _ => false) (toL τ)).flow).map fbits).sum

/-- The all-rows numeric cost of the merged code along `cm`. -/
def allRowBitsQM : ℕ :=
  ((compile (toTermPC chainP cellsY (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    cursor (fun _ => false) (toL τ)).flow).map fbits).sum

/-- The all-rows guide restricted to the cells `cm`. -/
def guideM : Gd :=
  restrictGuide cellsY (usubF (toL τ)) (toL τ)
    (gOpt3 cellsY (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) cursor (toL τ))

/-- The seven M5 components of the residual flows along `cm`. -/
def partsM : QRM5.Parts :=
  QRM5.partsPass (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) (usubF (toL τ))
    (guideM cm Y L ω j i t τ) (toL τ) [] cursor (fun _ => false)

/-- Anchor moves on the restricted contact order of `cm`. -/
def ancM : ℕ :=
  ancG (fun p b => reachC cellsY (usubF (toL τ)) b p)
    (gOpt3 cellsY (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) cursor (toL τ)).side
    (toL τ) [] cursor

/-- Gap-chain rotation bits of every rotation side along the guide `guideM`. -/
def rotM : ℕ :=
  2 * rotR (fun c A a => bitsL (chainP c A a)) (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
    (fun _ _ => true) (usubF (toL τ)) (guideM cm Y L ω j i t τ) (toL τ) [] cursor (fun _ => false)

/-- The hard residual of the merged code along `cm`. -/
def hardBitsM : ℕ :=
  ancM cm Y L ω j i t τ + (partsM cm Y L ω j i t τ).jmp + (partsM cm Y L ω j i t τ).leaf +
    rotM cm Y L ω j i t τ

/-- Headers, retained slot ports and markers of the residual flows along `cm`. -/
def easyBitsM : ℕ :=
  let p := partsM cm Y L ω j i t τ
  p.hdr + p.slot + p.mark

/-- The old hard residual (anchor field, jumps, leaves, rotation ports) along `cm`. -/
def hardBitsOldM : ℕ :=
  let p := partsM cm Y L ω j i t τ
  p.anc + p.jmp + p.leaf + p.rot

theorem partsM_anc :
    (partsM cm Y L ω j i t τ).anc =
      ancG (fun _ b => reachF (usubF (toL τ)) b)
        (gOpt3 cellsY (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) cursor (toL τ)).side
        (toL τ) [] cursor :=
  partsPass_anc _ _ _ _ _ _ _ _ _

theorem allRowBitsCM_eq (hB : BitsCEqStmt) :
    allRowBitsCM cm Y L ω j i t τ + (partsM cm Y L ω j i t τ).anc =
      allRowBitsM cm Y L ω j i t τ + ancM cm Y L ω j i t τ := by
  rw [partsM_anc]
  exact (hB L _ _ _ _ _ _ _).2

/-- **EXACT exchange along `cm`.** -/
theorem allRowBitsQM_eq (hC : CostEqStmt) (hB : BitsCEqStmt) :
    allRowBitsQM cm Y L ω j i t τ + (partsM cm Y L ω j i t τ).anc + (partsM cm Y L ω j i t τ).rot =
      allRowBitsM cm Y L ω j i t τ + ancM cm Y L ω j i t τ + rotM cm Y L ω j i t τ := by
  have e := bitsQC_exchange cellsY (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    cursor (fun _ => false) (toL τ) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
  rw [toTermPC_ports _ _ _ _ _ _ _ hC] at e
  have hp : (partsM cm Y L ω j i t τ).rot = 2 * rotR (fun c A a => bitsL (portsG c A a))
      (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) (usubF (toL τ))
      (guideM cm Y L ω j i t τ) (toL τ) [] cursor (fun _ => false) := by
    unfold partsM
    rw [partsPass_rot]
    exact rotR_mul _ _ 2 (fun _ _ _ _ => rfl) _ _ _ _ _ _ _ _ _
  have hA := allRowBitsCM_eq cm Y L ω j i t τ hB
  have e' : allRowBitsQM cm Y L ω j i t τ + 2 * rotR (fun c A a => bitsL (portsG c A a))
      (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) (usubF (toL τ))
      (guideM cm Y L ω j i t τ) (toL τ) [] cursor (fun _ => false) =
      allRowBitsCM cm Y L ω j i t τ + 2 * rotR (fun c A a => bitsL (chainP c A a))
      (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) (usubF (toL τ))
      (guideM cm Y L ω j i t τ) (toL τ) [] cursor (fun _ => false) := e
  have hq : rotM cm Y L ω j i t τ = 2 * rotR (fun c A a => bitsL (chainP c A a))
      (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) (usubF (toL τ))
      (guideM cm Y L ω j i t τ) (toL τ) [] cursor (fun _ => false) := rfl
  omega

/-- Any row selection at the same cut fits the all-rows count of the merged code along `cm`. -/
theorem term_writtenBits_le_chainM (hC : CostEqStmt) (hB : BitsCEqStmt) (pw : Wr) (Y' : YRuleC F γ)
    (hpw : pw = chainP) (he : Y'.cut = Y.cut) :
    ((compile ((toLExpM cm pw Y').code L ω j i t τ).flow).map fbits).sum ≤
      allRowBitsQM cm Y L ω j i t τ := by
  subst hpw
  unfold allRowBitsQM
  rw [← he]
  exact bitsQC_le_allRows hC hB _ _ _ _ _ _ _ _

/-- The window bits of the merged code are twice the label functional. -/
theorem win_chain_labM (hC : CostEqStmt) :
    ((compile ((toLExpM cm chainP Y).code L ω j i t τ).flow).map wlen).sum =
      2 * termLabelsM cm Y L ω j i t τ :=
  win_toTermQC _ _ _ _ _ _ _ hC

end Term

end QR3P.Gen
