import imbrie.QPBXEncF
import imbrie.QPBXRec
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTermsC
import imbrie.QPCodexCellRule
import imbrie.QPCodexShellAddressF3
import imbrie.QPGateCAsm
import imbrie.QPMergeTop
import imbrie.QPRun
import imbrie.QPSpineSel
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPT2Cover
import imbrie.QREncCells
import imbrie.QRM5Assembly
import imbrie.QXFinal3

/-! # QREnc · the QA reduction on the revised encoder

Round of 2026-12-09, encoder revision (`QR_ENC_spec.md`). New file only.

The revised expansion `toLExpR` is the third rule along the revised cells `cellsR` (one owner
position per rotation clock, `QREncCells.lean`). This file re-assembles the QA reduction of
`QPCodex.CellAsm` / `QRM5` on it:

* weights, rows, pivots and certificates transfer through decoding (`fiber_at_qStarR`,
  `rowsR_of_rows`, `pivotsR`, `dr_of_referenceR`, `bx_of_flowR`);
* the operation budget is proved outright: `5699 n ≤ 20000 n` (`opsR_le_grade`), so the early-overlap
  hypothesis of M1 (`EarlyOverlapBound`) is gone;
* the numeric bits split as in M5: retained shell fields (proved), headers, markers and slot ports
  (proved), and the hard residual `hardBitsR` (anchor moves, jumps, leaves, rotation ports), which
  stays a hypothesis (`HardResidualBoundR`, same constant `122716/4` as `QRM5.HardResidualBound`);
* the window is `2 · labF3` along the revised cells (`LabelBoundR`, same constant `35000`).

Headline: `qaStatement_spineR`. Its class, inertness, geometry and Dan hypotheses are those of
`QRM5.qaStatement_spineI_of_hard`. -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel PX QPRun QPT2Cat QPT2Cover QPT2Code QPBXT QPBXTC CLEx
open QPBXEncF QPGateC QPBXTCLink QPMerge QPSpine QPBXTCCertP QXFinal3
open QPCodex.CellRule QPCodex.CellAsm QPCodex.ShellAddress

namespace QREnc

/-! ## 1. Weights, rows, pivots and certificates through decoding -/

section Pieces
variable {F : RuleFam} {γ : ℝ} {Y : YRuleC F γ}

/-- Each code of a surviving term has exactly that term in its fiber. -/
theorem fiber_eq_evalR {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} {T : Term} {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpR Y) L ω j i t)
    (hc : (toLExpR Y).code L ω j i t τ = T) :
    fiberC (toLExpR Y) L ω j i t T = lEvalC τ := by
  let ts := (ltsC (toLExpR Y) L ω j i t).filter fun a => decide ((toLExpR Y).code L ω j i t a = T)
  have hm : τ ∈ ts := List.mem_filter.mpr ⟨hτ, decide_eq_true hc⟩
  have hle : ts.length ≤ 1 := fiberLenR Y L ω j i t T
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (le_antisymm hle (List.length_pos_of_mem hm))
  have hat : τ = a := by simpa [ha] using hm
  change (ts.map lEvalC).sum = _
  simp [ha, hat]

/-- KEPT at the revised code, from KEPT at the canonical code. -/
theorem keptR_of_kept (hK : KeptStmtC Y) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpR Y) L ω j i t) :
    QPBXY.rowsAll (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ) ≤
      QPBX.keptFac F γ L ω j i ((toLExpR Y).code L ω j i t τ) *
        QPBXY.eFac F γ (ersYC Y L ω j i t τ) := by
  rw [QPBXLab.keptFac_perm (keptRows_perm_R Y hτ)]
  exact hK L ω j i t hf τ hτ

/-- The physical per-term weight bounds the whole fiber because the revised code is injective. -/
theorem fiber_of_physical_weightsR {c : QPBX.Consts} {K Cw ρw : ℝ}
    (hK : 0 ≤ K) (hS : StructStmtC Y K) (hR : KeptStmtC Y)
    (hW : QPBXTCWeight.WeightStmtC0 Y K Cw ρw) (hB : BudgetStmtC Y c)
    (hC : Cw ≤ c.Cbx) (hρ : ρw ≤ c.ρ)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1)
    (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1) (hκ : 0 ≤ (F.P γ).κ) :
    FiberBC (toLExpR Y) c := by
  intro L ω j i t hf T hT
  obtain ⟨τ, hτ, hc⟩ := mem_codesC _ _ _ _ _ _ hT
  rw [fiber_eq_evalR hτ hc]
  let n : ℝ := grade F γ ω L j i
  let M := Weak.tM (F.Pr γ ω) (St F γ ω L j) i t
  let E := (F.P γ).ε ^ (n - ρw * n)
  let ers := ersYC Y L ω j i t τ
  let kf := QPBX.keptFac F γ L ω j i T
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hE : 0 < E := Real.rpow_pos_of_pos hε0 _
  have hkf : 0 ≤ kf := QPBXY.keptFac_nonneg F γ L ω j i T
  have her : 0 ≤ QPBXY.eFac F γ ers := QPBXY.eFac_nonneg hε0 hτ0 _
  have hrow := keptR_of_kept hR hf hτ
  rw [hc] at hrow
  have hw0 := QPBXY.wN_nonneg hK (toL τ)
  have hw : QPBXY.wN K (toL τ) ≤ M * Real.exp (Cw * n) * E := hW L ω j i t hf τ hτ
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left (hw0.trans hw) hE) (Real.exp_pos _)
  have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC hn)
  have hmajor := hw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hM) hE.le)
  have hub := QPBXA.perTerm_le_ubound c (i := i) (t := t) hε0 hε1 hτ0 hτ1 hκ hM (ρw * n) ers
    (mul_le_mul_of_nonneg_right hρ hn) (hB L ω j i t τ).1 (hB L ω j i t τ).2
  calc
    ‖lEvalC τ‖ ≤ QPBXY.wN K (toL τ) * QPBXY.rowsAll (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
        (toL τ) := hS L ω j i t hf τ hτ
    _ ≤ QPBXY.wN K (toL τ) * (kf * QPBXY.eFac F γ ers) := mul_le_mul_of_nonneg_left hrow hw0
    _ ≤ (M * Real.exp (c.Cbx * n) * E) * (kf * QPBXY.eFac F γ ers) :=
      mul_le_mul_of_nonneg_right hmajor (mul_nonneg hkf her)
    _ = (M * Real.exp (c.Cbx * n) * E * QPBXY.eFac F γ ers) * kf := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hub hkf

/-- ROWS at the revised code. -/
theorem rowsR_of_rows (h : RowsStmtC Y) : RowsBC (toLExpR Y) := by
  intro L ω j i t hf τ hτ r hr
  exact h L ω j i t hf τ hτ r ((keptRows_perm_R Y hτ).subset hr)

/-- Certificate transfer on the gap domain: equal history, mask and pivots, permuted rows. -/
theorem dr_of_referenceR {T2 : T2Par} (h : DRStmtCG T2 Y) : DRBCG T2 (toLExpR Y) := by
  intro L ω j i t hf τ hτ
  let T := (toLExpC Y).code L ω j i t τ
  let T' := (toLExpR Y).code L ω j i t τ
  refine drPermG T2 F γ L _ _ (toClass (QPBX.recSt F γ L ω j i T))
    (toClass (QPBX.recSt F γ L ω j i T')) ?_ ?_ ?_ (keptRows_perm_R Y hτ).symm
    (h L ω j i t hf τ hτ)
  · change (QPBX.recSt _ _ _ _ _ _ T).mask = (QPBX.recSt _ _ _ _ _ _ T').mask
    rw [QUBxRowsRef.recSt_mask, QUBxRowsRef.recSt_mask]
  · change (QPBX.recSt _ _ _ _ _ _ T).hist = (QPBX.recSt _ _ _ _ _ _ T').hist
    rw [QUBxRowsRef.recSt_hist, QUBxRowsRef.recSt_hist]
  · change (QPBX.recSt _ _ _ _ _ _ T).piv = (QPBX.recSt _ _ _ _ _ _ T').piv
    rw [QUBxRowsRef.recSt_piv, QUBxRowsRef.recSt_piv]
    rfl

/-- Reading the pivot from the revised code gives its original box certificate. -/
theorem pivotsR (T2 : T2Par) (Y : YRuleC F γ) : PivBC T2 (toLExpR Y) := by
  intro L ω j i t _ τ _ b hb q hq hqB
  let T := (toLExpR Y).code L ω j i t τ
  change b ∈ (QPBX.recSt F γ L ω j i T).piv at hb
  rw [QUBxRowsRef.recSt_piv] at hb
  have hb' : (pivRC Y L ω j i t b) = true := (List.mem_filter.mp hb).2
  simp only [pivRC, Bool.and_eq_true, decide_eq_true_eq] at hb'
  change q ∈ I1OpRun.birthsAt (QPBX.recSt F γ L ω j i T).hist b.k at hq
  rw [QUBxRowsRef.recSt_hist] at hq
  rw [QUBxRowsRef.locBox_eq]
  exact hb'.2 q hq hqB

end Pieces

/-- The physical weight theorem for the revised selected expansion. -/
theorem fiber_at_qStarR {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) :
    FiberBC (toLExpR (YRuleF3COG (P := P) (q := QUConst.qStar) γ)) (cBX QUConst.qStar) := by
  have hε := QXFinal.eps_X hγ
  exact fiber_of_physical_weightsR QPBXTCStruct.Kst_nonneg (QPBXTCStruct.struct_rule P _ γ hγ _)
    (kept_F3OG hγ) (QPBXF.weight0_ofCut (yRuleF3COG_cut γ)
      (QPBXTCWeightCore.weight0_F3O γ hγ (QPBXTCCresFin.spine_F3 hγ) (QPBXTCCresFin.coinc_F3 hγ _)
        QPBXTCWeightEq.wNEq (QPBXTCWeightLeaf.resOneCell_F3 hγ) (QPBXTCWeightLeaf.prefixSharp_F3 hγ)))
    (budget_YRuleYCxG _ _ _ _ _ (by show (0 : ℝ) ≤ QPConstEx.CET2; norm_num [QPConstEx.CET2])
      (by show (0 : ℝ) ≤ QPConstEx.VT2; norm_num [QPConstEx.VT2]))
    (QPBXTCWeightCore.cw_le_16.trans (by show (16 : ℝ) ≤ QPConstEx.CT2 / 2; norm_num [QPConstEx.CT2]))
    QPBXY.rho_row hε.1 hε.2 (QPConstEx.τT_pos _) (QPConstEx.τT_le_one _) QPConstEx.κT_pos.le

section BX
variable (P : DisorderLaw)
local notation "F" => F3 P QUConst.qStar
local notation "T2" => T3 P QUConst.qStar
local notation "c" => cBX QUConst.qStar

/-- The revised selected encoder supplies the Type II expansion on the gap domain. -/
theorem bx_of_flowR {γ : ℝ} (hγ : (F).InRange γ)
    (hf : FlowBC (toLExpR (YRuleF3COG (P := P) (q := QUConst.qStar) γ)) c)
    (hSel : SelCertGStmt F γ (cutYO F γ (2 / 3)) T2 QPBXY.kT) : BXTheoremG T2 F γ c := by
  let Y := YRuleF3COG (P := P) (q := QUConst.qStar) γ
  have hsel := rows_dr_of_selCxG _ _ _ _ _ (sel_of_splitCxG _ _ _ _ _ (rowsAll_F3O γ hγ)
    (drSel_F3OG hγ (QPBXTCCresFin.spine_F3 hγ) (QPBXTCCresFin.coinc_F3 hγ _) hSel))
  refine bx_of_piecesCG (X := toLExpR Y) (fun L ω j i t => sumBC_yrule Y L ω j i t)
    (fiber_at_qStarR hγ) (countBC_of_code QPBXM4C.hCodeCount hf
      (fun L ω j i t => ⟨pivRC Y L ω j i t, fun _ => rfl⟩)
      (fun L ω j i t τ => wordFlow_R Y L ω j i t τ) (QPBXW3.grade_one_F3 hγ)
      (QUConst.condQ_qStar P).flow_nonneg (QUConst.condQ_qStar P).asm_row)
    (rowsR_of_rows hsel.1) (pivotsR T2 Y) (dr_of_referenceR hsel.2) hf ?_ ?_
  · show (0 : ℝ) ≤ QPConstEx.CET2
    norm_num [QPConstEx.CET2]
  · show (0 : ℝ) ≤ QPConstEx.VT2
    norm_num [QPConstEx.VT2]

end BX

/-! ## 2. Window and numeric bits of the revised code -/

section Term
variable {F : RuleFam} {γ : ℝ} (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L)
local notation "cellsY" => cellsR F γ L ω j i t (Y.cut L ω j i t)
local notation "cursor" => (CD.lo (key F γ ω L j i) + 1)

/-- Minimum first-pass window of the revised encoder for this term. -/
def termLabelsR : ℕ :=
  labF3 cellsY (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
    (fun (σ : SInfo L) (_ : KRow) => Y.keep L ω j i t τ σ) cursor (toL τ)

theorem termLabelsR_of_cut (Y' : YRuleC F γ) (he : Y'.cut = Y.cut) :
    termLabelsR Y' L ω j i t τ = termLabelsR Y L ω j i t τ := by
  unfold termLabelsR
  rw [he]
  exact labF3_rows_eq _ _ _ _ _ _ _ _

/-- The window bits of the revised code are twice its label functional. -/
theorem win_R : ((compile ((toLExpR Y).code L ω j i t τ).flow).map wlen).sum =
    2 * termLabelsR Y L ω j i t τ :=
  win_toTermF3 _ _ _ _ _ _ (toL τ)

/-- The compiled two-pass numeric cost of the revised code with every row retained. -/
def allRowBitsR : ℕ :=
  ((compile (toTermF3 cellsY (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    cursor (fun _ => false) (toL τ)).flow).map fbits).sum

/-- Any row selection at the same cut fits the all-rows count. -/
theorem term_writtenBits_leR (Y' : YRuleC F γ) (he : Y'.cut = Y.cut) :
    ((compile ((toLExpR Y').code L ω j i t τ).flow).map fbits).sum ≤ allRowBitsR Y L ω j i t τ := by
  unfold allRowBitsR
  rw [← he]
  exact writtenBits_le_allRows _ _ _ _ _ _ _ _

/-- The guide used by the all-rows revised code (restricted to the revised cells). -/
def guideR : Gd :=
  restrictGuide cellsY (usubF (toL τ)) (toL τ)
    (gOpt3 cellsY (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) cursor (toL τ))

/-- The seven M5 components of the residual flows of the revised code. -/
def partsR : QRM5.Parts :=
  QRM5.partsPass (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) (usubF (toL τ))
    (guideR Y L ω j i t τ) (toL τ) [] cursor (fun _ => false)

/-- **The hard residual of the revised code**: anchor moves, jumps, leaves, rotation ports. -/
def hardBitsR : ℕ :=
  let p := partsR Y L ω j i t τ
  p.anc + p.jmp + p.leaf + p.rot

/-- Headers, retained slot ports and markers of the residual flows. -/
def easyBitsR : ℕ :=
  let p := partsR Y L ω j i t τ
  p.hdr + p.slot + p.mark

theorem residualR_eq :
    residualBits cellsY (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) cursor (toL τ) =
      hardBitsR Y L ω j i t τ + easyBitsR Y L ω j i t τ := by
  have h := QRM5.cost_residualPass (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    (usubF (toL τ)) (guideR Y L ω j i t τ) (toL τ) [] cursor (fun _ => false)
  unfold residualBits
  rw [show restrictGuide cellsY (usubF (toL τ)) (toL τ)
    (gOpt3 cellsY (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) cursor (toL τ)) =
      guideR Y L ω j i t τ from rfl, h]
  simp only [QRM5.Parts.total, hardBitsR, easyBitsR, partsR]
  omega

end Term

/-! ## 3. Physical estimates on the revised code -/

section Run
variable {P : DisorderLaw} {q : Par} {γ : ℝ} (hγ : (F3 P q).InRange γ)
local notation "F" => F3 P q
local notation "Yref" => YRuleF3CO (P := P) (q := q) γ
variable {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (F3 P q) γ ω L j).ord.idx}
    {t : ShellIx (St (F3 P q) γ ω L j).aIdx} (hf : CapFail (F3 P q) γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ ltsC (toLExpC (YRuleF3CO (P := P) (q := q) γ)) L ω j i t)

include hγ hf hτ in
/-- Headers, markers and retained slot ports of the revised residual flows. -/
theorem easyBitsR_le_grade :
    3 * (4 * easyBitsR Yref L ω j i t τ) ≤ 116227 * grade F γ ω L j i := by
  have ha : τ ∈ labelingsC (stdPlanC (YRuleC.cut Yref L ω j i t)) (texShellAtC F γ ω L j i t) :=
    (List.mem_filter.mp hτ).1
  have hnp := QRM5.npSlots_labelingsC _ _ τ ha
  have hh := QRM5.hdr_le_opsB (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    (usubF (toL τ)) (guideR Yref L ω j i t τ) (toL τ) [] (CD.lo (key F γ ω L j i) + 1) (fun _ => false)
  have hm := QRM5.mark_le_opsB (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    (usubF (toL τ)) (guideR Yref L ω j i t τ) (toL τ) [] (CD.lo (key F γ ω L j i) + 1) (fun _ => false)
  have hs := QRM5.slot_le_bitsB (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    (usubF (toL τ)) (guideR Yref L ω j i t τ) (toL τ) hnp [] (CD.lo (key F γ ω L j i) + 1)
    (fun _ => false) (CD.lo (key F γ ω L j i) + 1)
  have hb := QPBXRun.opsRun_F3O_K (P := P) (q := q) γ hγ (QPBXTCCresFin.spine_F3 hγ)
    (QPBXTCCresFin.coinc_F3 hγ _) (Ko := 151) le_rfl L ω j i t hf τ hτ
  have hn : 4 + QPBXFlow.opsB (toL τ) ≤ 151 * grade F γ ω L j i := by exact_mod_cast hb
  have hB := QPBXBitsInv.bitsRun_F3O (P := P) (q := q) γ hγ (Kb := 7217) le_rfl L ω j i t hf τ hτ
  have hN : QPBXFlow.bitsB (toL τ) (CD.lo (key F γ ω L j i) + 1) ≤ 7217 * grade F γ ω L j i := by
    exact_mod_cast hB
  simp only [easyBitsR, partsR]
  omega

include hγ hf hτ in
/-- **Exact split of the revised all-rows cost**: residual plus principal shell fields, the
latter at most `38541/4` per grade. -/
theorem allRowBitsR_split :
    ∃ fields, allRowBitsR Yref L ω j i t τ = hardBitsR Yref L ω j i t τ + easyBitsR Yref L ω j i t τ +
      fields ∧ 4 * fields ≤ 38541 * grade F γ ω L j i := by
  let cut := YRuleC.cut Yref L ω j i t
  have ha : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t) := (List.mem_filter.mp hτ).1
  let c := CD.lo (key F γ ω L j i) + 1
  have hp : Placed (toL τ) c :=
    principalSlots_placed (P := P) (q := q) (i := i) (t := t) hγ hf hτ c
  obtain ⟨he, hu⟩ := written_split (cellsR F γ L ω j i t cut) (plusRun F γ ω L)
    (QPT2RL.actRow F γ L ω) (fun _ _ => true) c (fun _ => false) (toL τ) hp
  have hs := QPCodex.PhysicalRowBits.shellSlots_at_cap (P := P) (q := q) (i := i) (t := t) (τ := τ) hγ hf cut ha
  have hb := addresses_rows_le_bitsB (toL τ) hs c
  have hB := QPBXBitsInv.bitsRun_F3O (P := P) (q := q) γ hγ (Kb := 7217) le_rfl L ω j i t hf τ hτ
  have hN : QPBXFlow.bitsB (toL τ) c ≤ 7217 * grade F γ ω L j i := by exact_mod_cast hB
  have hm := orientationBits_le (guideR Yref L ω j i t τ) (toL τ) []
  have ht := QPBXTCStruct.clt_root F γ ω L cut j i t τ ha
  have hsc := shellCount_le_opsB τ ht
  have ho := QPBXRun.opsRun_F3O_K (P := P) (q := q) γ hγ (QPBXTCCresFin.spine_F3 hγ)
    (QPBXTCCresFin.coinc_F3 hγ _) (Ko := 151) le_rfl L ω j i t hf τ hτ
  have hn : 4 + QPBXFlow.opsB (toL τ) ≤ 151 * grade F γ ω L j i := by exact_mod_cast ho
  have hr := residualR_eq Yref L ω j i t τ
  refine ⟨markerBits (cellsR F γ L ω j i t cut) (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun _ _ => true) c (toL τ) +
    (allRowBitsR Yref L ω j i t τ - (residualBits (cellsR F γ L ω j i t cut) (plusRun F γ ω L)
      (QPT2RL.actRow F γ L ω) (fun _ _ => true) c (toL τ) + markerBits (cellsR F γ L ω j i t cut)
        (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) c (toL τ))), ?_, ?_⟩
  · change allRowBitsR Yref L ω j i t τ = _ at he
    change residualBits (cellsR F γ L ω j i t cut) (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun _ _ => true) c (toL τ) = _ at hr
    omega
  · change markerBits (cellsR F γ L ω j i t cut) (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun _ _ => true) c (toL τ) ≤ _ at hm
    change allRowBitsR Yref L ω j i t τ - _ ≤ addressAllowance (toL τ) at hu
    omega

end Run

/-! ## 4. The QA reduction on the revised encoder -/

section Star
variable (P : DisorderLaw)
local notation "F" => F3 P QUConst.qStar
local notation "Yref" γ => YRuleF3CO (P := P) (q := QUConst.qStar) γ
local notation "Ysel" γ => YRuleF3COG (P := P) (q := QUConst.qStar) γ

/-- **The window hypothesis of the revised encoder** (cf. `QPCodex.CellAsm.LabelBound`). -/
def LabelBoundR (q : Par) (γ : ℝ) (w : ℕ) : Prop :=
  ∀ L ω j (i : (St (F3 P q) γ ω L j).ord.idx) (t : ShellIx (St (F3 P q) γ ω L j).aIdx),
    CapFail (F3 P q) γ L ω j i t → ∀ τ ∈ ltsC (toLExpR (YRuleF3CO (P := P) (q := q) γ)) L ω j i t,
      termLabelsR (YRuleF3CO (P := P) (q := q) γ) L ω j i t τ ≤ w * grade (F3 P q) γ ω L j i

/-- **The open M5 residual on the revised encoder** (cf. `QRM5.HardResidualBound`, same constant). -/
def HardResidualBoundR (γ : ℝ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpR (Yref γ)) L ω j i t,
      4 * hardBitsR (Yref γ) L ω j i t τ ≤ 122716 * grade F γ ω L j i

/-- **The all-rows numeric hypothesis of the revised encoder** (cf. `AllRowsBitsBound`). -/
def AllRowsBitsBoundR (γ : ℝ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpR (Yref γ)) L ω j i t,
      allRowBitsR (Yref γ) L ω j i t τ ≤ 50000 * grade F γ ω L j i

/-- The hard residual pays the all-rows cost: `3·122716 + 116227 + 3·38541 ≤ 12·50000`. -/
theorem allRowsR_of_hard {γ : ℝ} (hγ : (F).InRange γ) (hh : HardResidualBoundR P γ) :
    AllRowsBitsBoundR P γ := by
  intro L ω j i t hf τ hτ
  have he := easyBitsR_le_grade (P := P) (q := QUConst.qStar) (i := i) (t := t) hγ hf hτ
  obtain ⟨fl, hs, hfl⟩ := allRowBitsR_split (P := P) (q := QUConst.qStar) (i := i) (t := t) hγ hf hτ
  have h := hh L ω j i t hf τ hτ
  omega

/-- **FLOW-R**: the revised selected code fits the three count constants of `qStar`, from the
all-rows bit bound and the window bound. The operation count is proved (`5699 n`). -/
theorem flowR {γ : ℝ} (hγ : (F).InRange γ) (hb : AllRowsBitsBoundR P γ)
    (hw : LabelBoundR P QUConst.qStar γ 35000) : FlowBC (toLExpR (Ysel γ)) (cBX QUConst.qStar) := by
  intro L ω j i t hf τ hτ
  let n := grade F γ ω L j i
  let T := (toLExpR (Ysel γ)).code L ω j i t τ
  have hcut := yRuleF3COG_cut (P := P) (q := QUConst.qStar) γ
  have href : τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t := by
    have h := survivors_of_cut (Yref γ) L ω j i t (Ysel γ) hcut
    rw [ltsC_F3, ltsC_F3] at h
    rw [ltsC_R] at hτ
    rw [← h]
    exact hτ
  have hrefR : τ ∈ ltsC (toLExpR (Yref γ)) L ω j i t := by rw [ltsC_R]; exact href
  have hop : (QPT2Code.compile T.flow).length ≤ 5699 * n := by
    show (QPT2Code.compile (toTermF3 (cellsR F γ L ω j i t (YRuleC.cut (Ysel γ) L ω j i t)) _ _ _ _ _
      (toL τ)).flow).length ≤ _
    rw [hcut]
    exact opsR_le_grade hγ i t hf href _ _ _ _ _
  have hbit : ((QPT2Code.compile T.flow).map fbits).sum ≤ 50000 * n :=
    (term_writtenBits_leR (Yref γ) L ω j i t τ (Ysel γ) hcut).trans (hb L ω j i t hf τ hrefR)
  have hwin : ((QPT2Code.compile T.flow).map wlen).sum = 2 * termLabelsR (Ysel γ) L ω j i t τ :=
    win_R _ _ _ _ _ _ τ
  rw [termLabelsR_of_cut (Yref γ) L ω j i t τ (Ysel γ) hcut] at hwin
  have hlab := hw L ω j i t hf τ hrefR
  obtain ⟨hcO, hcB, hcW⟩ := (QUConst.condQ_qStar P).flow_eq
  change ((QPT2Code.compile T.flow).length : ℝ) ≤ QUConst.qStar.cO * n ∧
    (((QPT2Code.compile T.flow).map fbits).sum : ℝ) ≤ QUConst.qStar.cB * n ∧
    (((QPT2Code.compile T.flow).map wlen).sum : ℝ) ≤ QUConst.qStar.cW * n
  rw [hcO, hcB, hcW]
  refine ⟨?_, ?_, ?_⟩
  · have h : (QPT2Code.compile T.flow).length ≤ 20000 * n := hop.trans (Nat.mul_le_mul_right _ (by decide))
    exact_mod_cast h
  · exact_mod_cast hbit
  · have h : ((QPT2Code.compile T.flow).map wlen).sum ≤ 70000 * n := by
      change _ ≤ _ * grade F γ ω L j i
      omega
    exact_mod_cast h

/-- **The QA theorem on the revised encoder, all-rows form.** No mask-multiplicity or
early-overlap hypothesis (M1 is discharged). -/
theorem qaStatement_spineR_of_allRows (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (hb : ∀ γ, (F).InRange γ → AllRowsBitsBoundR P γ)
    (hw : ∀ γ, (F).InRange γ → LabelBoundR P QUConst.qStar γ 35000)
    (hCls : ∀ γ, (F).InRange γ → ClsInputsW P γ (geoI F γ (ι γ)))
    (hI : ∀ γ, (F).InRange γ → YInertR F γ (cutYO F γ (2 / 3)) (geoI F γ (ι γ)))
    (hGeo : ∀ γ (hγ : (F).InRange γ), GeoOpenR P (geoI F γ (ι γ)) hγ (ledSp P γ))
    (hD : DanFieldsQ P) : ImbrieModel.QAStatement P := by
  apply qaStatement_of_remaining3CertG P (remaining3CertG_at (QUConst.condQ_qStar P).S_pos
    QPMRStar.parBorel_qStar (danFieldsAt_qStar hD) _)
  intro γ hγ
  exact bx_of_flowR P hγ (flowR P hγ (hb γ hγ) (hw γ hγ))
    (selCertG_spineI P hγ (ι γ) (QPCodex.ledgOK_sp P hγ) (hCls γ hγ) (hI γ hγ) (hGeo γ hγ))

/-- **`qaStatement_spineR`**: the M5-reduced spine (`QRM5.qaStatement_spineI_of_hard`) with the
encoder swapped for the revised one and the early-overlap hypothesis (M1) removed. -/
theorem qaStatement_spineR (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (hb : ∀ γ, (F).InRange γ → HardResidualBoundR P γ)
    (hw : ∀ γ, (F).InRange γ → LabelBoundR P QUConst.qStar γ 35000)
    (hCls : ∀ γ, (F).InRange γ → ClsInputsW P γ (geoI F γ (ι γ)))
    (hI : ∀ γ, (F).InRange γ → YInertR F γ (cutYO F γ (2 / 3)) (geoI F γ (ι γ)))
    (hGeo : ∀ γ (hγ : (F).InRange γ), GeoOpenR P (geoI F γ (ι γ)) hγ (ledSp P γ))
    (hD : DanFieldsQ P) : ImbrieModel.QAStatement P :=
  qaStatement_spineR_of_allRows P ι (fun γ hγ => allRowsR_of_hard P hγ (hb γ hγ)) hw hCls hI hGeo hD

end Star
end QREnc

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QREnc
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem fiber_at_qStarRg {P : DisorderLaw} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) :
    FiberBC (toLExpR (YRuleF3COGg Crec (P := P) (q := QUConst.qStar) γ)) (cBXg Crec QUConst.qStar) := by
  have hε := QXFinal.eps_X hγ
  exact fiber_of_physical_weightsR QPBXTCStruct.Kst_nonneg (QPBXTCStruct.struct_ruleg P _ γ hγ _)
    (kept_F3OGg hγ) (QPBXF.weight0_ofCut (yRuleF3COG_cutg (Crec := Crec) γ)
      (QPBXTCWeightCore.weight0_F3Og γ hγ (QPBXTCCresFin.spine_F3g hγ) (QPBXTCCresFin.coinc_F3g hγ _)
        QPBXTCWeightEq.wNEq (QPBXTCWeightLeaf.resOneCell_F3g hγ) (QPBXTCWeightLeaf.prefixSharp_F3g hγ)))
    (budget_YRuleYCxG _ _ _ _ _ (by show (0 : ℝ) ≤ Crec.CE; exact QRPC.Adm.CE_nonneg)
      (by show (0 : ℝ) ≤ QPConstEx.VT2; norm_num [QPConstEx.VT2]))
    (QPBXTCWeightCore.cw_le_16.trans (by show (16 : ℝ) ≤ QPConstEx.CT2 / 2; norm_num [QPConstEx.CT2]))
    QPBXY.rho_row hε.1 hε.2 (QPConstEx.τT_pos _) (QPConstEx.τT_le_one _) QPConstEx.κT_pos.le

end QREnc
namespace QREnc
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (P : DisorderLaw)
local notation "F" => (F3g Crec) P QUConst.qStar
local notation "T2" => (T3g Crec) P QUConst.qStar
local notation "c" => (cBXg Crec) QUConst.qStar

theorem bx_of_flowRg {γ : ℝ} (hγ : (F).InRange γ)
    (hf : FlowBC (toLExpR (YRuleF3COGg Crec (P := P) (q := QUConst.qStar) γ)) c)
    (hSel : SelCertGStmt F γ (cutYO F γ (2 / 3)) T2 (QPBXY.kTg Crec)) : BXTheoremG T2 F γ c := by
  let Y := YRuleF3COGg Crec (P := P) (q := QUConst.qStar) γ
  have hsel := rows_dr_of_selCxG _ _ _ _ _ (sel_of_splitCxG _ _ _ _ _ (rowsAll_F3Og γ hγ)
    (drSel_F3OGg hγ (QPBXTCCresFin.spine_F3g hγ) (QPBXTCCresFin.coinc_F3g hγ _) hSel))
  refine bx_of_piecesCG (X := toLExpR Y) (fun L ω j i t => sumBC_yrule Y L ω j i t)
    (fiber_at_qStarRg hγ) (countBC_of_code QPBXM4C.hCodeCount hf
      (fun L ω j i t => ⟨pivRC Y L ω j i t, fun _ => rfl⟩)
      (fun L ω j i t τ => wordFlow_R Y L ω j i t τ) (QPBXW3.grade_one_F3g hγ)
      (QUConst.condQ_qStarg (Crec := Crec) P).flow_nonneg (QUConst.condQ_qStarg (Crec := Crec) P).asm_row)
    (rowsR_of_rows hsel.1) (pivotsR T2 Y) (dr_of_referenceR hsel.2) hf ?_ ?_
  · show (0 : ℝ) ≤ Crec.CE
    exact QRPC.Adm.CE_nonneg
  · show (0 : ℝ) ≤ QPConstEx.VT2
    norm_num [QPConstEx.VT2]

end QREnc
namespace QREnc
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : Par} {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
variable {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (F3g Crec P q) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx} (hf : CapFail (F3g Crec P q) γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ ltsC (toLExpC (YRuleF3COg Crec (P := P) (q := q) γ)) L ω j i t)
local notation "F" => (F3g Crec) P q
local notation "Yref" => YRuleF3COg Crec (P := P) (q := q) γ
include hγ hf hτ in
theorem easyBitsR_le_gradeg :
    3 * (4 * easyBitsR Yref L ω j i t τ) ≤ 116227 * grade F γ ω L j i := by
  have ha : τ ∈ labelingsC (stdPlanC (YRuleC.cut Yref L ω j i t)) (texShellAtC F γ ω L j i t) :=
    (List.mem_filter.mp hτ).1
  have hnp := QRM5.npSlots_labelingsC _ _ τ ha
  have hh := QRM5.hdr_le_opsB (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    (usubF (toL τ)) (guideR Yref L ω j i t τ) (toL τ) [] (CD.lo (key F γ ω L j i) + 1) (fun _ => false)
  have hm := QRM5.mark_le_opsB (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    (usubF (toL τ)) (guideR Yref L ω j i t τ) (toL τ) [] (CD.lo (key F γ ω L j i) + 1) (fun _ => false)
  have hs := QRM5.slot_le_bitsB (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    (usubF (toL τ)) (guideR Yref L ω j i t τ) (toL τ) hnp [] (CD.lo (key F γ ω L j i) + 1)
    (fun _ => false) (CD.lo (key F γ ω L j i) + 1)
  have hb := QPBXRun.opsRun_F3O_Kg (P := P) (q := q) γ hγ (QPBXTCCresFin.spine_F3g hγ)
    (QPBXTCCresFin.coinc_F3g hγ _) (Ko := 151) le_rfl L ω j i t hf τ hτ
  have hn : 4 + QPBXFlow.opsB (toL τ) ≤ 151 * grade F γ ω L j i := by exact_mod_cast hb
  have hB := QPBXBitsInv.bitsRun_F3Og (P := P) (q := q) γ hγ (Kb := 7217) le_rfl L ω j i t hf τ hτ
  have hN : QPBXFlow.bitsB (toL τ) (CD.lo (key F γ ω L j i) + 1) ≤ 7217 * grade F γ ω L j i := by
    exact_mod_cast hB
  simp only [easyBitsR, partsR]
  omega

include hγ hf hτ in
theorem allRowBitsR_splitg :
    ∃ fields, allRowBitsR Yref L ω j i t τ = hardBitsR Yref L ω j i t τ + easyBitsR Yref L ω j i t τ +
      fields ∧ 4 * fields ≤ 38541 * grade F γ ω L j i := by
  let cut := YRuleC.cut Yref L ω j i t
  have ha : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t) := (List.mem_filter.mp hτ).1
  let c := CD.lo (key F γ ω L j i) + 1
  have hp : Placed (toL τ) c :=
    principalSlots_placedg (Crec := Crec) (P := P) (q := q) (i := i) (t := t) hγ hf hτ c
  obtain ⟨he, hu⟩ := written_split (cellsR F γ L ω j i t cut) (plusRun F γ ω L)
    (QPT2RL.actRow F γ L ω) (fun _ _ => true) c (fun _ => false) (toL τ) hp
  have hs := QPCodex.PhysicalRowBits.shellSlots_at_capg (P := P) (q := q) (i := i) (t := t) (τ := τ) hγ hf cut ha
  have hb := addresses_rows_le_bitsB (toL τ) hs c
  have hB := QPBXBitsInv.bitsRun_F3Og (P := P) (q := q) γ hγ (Kb := 7217) le_rfl L ω j i t hf τ hτ
  have hN : QPBXFlow.bitsB (toL τ) c ≤ 7217 * grade F γ ω L j i := by exact_mod_cast hB
  have hm := orientationBits_le (guideR Yref L ω j i t τ) (toL τ) []
  have ht := QPBXTCStruct.clt_root F γ ω L cut j i t τ ha
  have hsc := shellCount_le_opsB τ ht
  have ho := QPBXRun.opsRun_F3O_Kg (P := P) (q := q) γ hγ (QPBXTCCresFin.spine_F3g hγ)
    (QPBXTCCresFin.coinc_F3g hγ _) (Ko := 151) le_rfl L ω j i t hf τ hτ
  have hn : 4 + QPBXFlow.opsB (toL τ) ≤ 151 * grade F γ ω L j i := by exact_mod_cast ho
  have hr := residualR_eq Yref L ω j i t τ
  refine ⟨markerBits (cellsR F γ L ω j i t cut) (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun _ _ => true) c (toL τ) +
    (allRowBitsR Yref L ω j i t τ - (residualBits (cellsR F γ L ω j i t cut) (plusRun F γ ω L)
      (QPT2RL.actRow F γ L ω) (fun _ _ => true) c (toL τ) + markerBits (cellsR F γ L ω j i t cut)
        (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) c (toL τ))), ?_, ?_⟩
  · change allRowBitsR Yref L ω j i t τ = _ at he
    change residualBits (cellsR F γ L ω j i t cut) (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun _ _ => true) c (toL τ) = _ at hr
    omega
  · change markerBits (cellsR F γ L ω j i t cut) (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun _ _ => true) c (toL τ) ≤ _ at hm
    change allRowBitsR Yref L ω j i t τ - _ ≤ addressAllowance (toL τ) at hu
    omega

end QREnc
namespace QREnc
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
variable (P : DisorderLaw)
local notation "F" => (F3g Crec) P QUConst.qStar
local notation "Yref" γ => YRuleF3COg Crec (P := P) (q := QUConst.qStar) γ
local notation "Ysel" γ => YRuleF3COGg Crec (P := P) (q := QUConst.qStar) γ

def LabelBoundRg (q : Par) (γ : ℝ) (w : ℕ) : Prop :=
  ∀ L ω j (i : (St (F3g Crec P q) γ ω L j).ord.idx) (t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx),
    CapFail (F3g Crec P q) γ L ω j i t → ∀ τ ∈ ltsC (toLExpR (YRuleF3COg Crec (P := P) (q := q) γ)) L ω j i t,
      termLabelsR (YRuleF3COg Crec (P := P) (q := q) γ) L ω j i t τ ≤ w * grade (F3g Crec P q) γ ω L j i

def HardResidualBoundRg (γ : ℝ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpR (Yref γ)) L ω j i t,
      4 * hardBitsR (Yref γ) L ω j i t τ ≤ 122716 * grade F γ ω L j i

def AllRowsBitsBoundRg (γ : ℝ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpR (Yref γ)) L ω j i t,
      allRowBitsR (Yref γ) L ω j i t τ ≤ 50000 * grade F γ ω L j i

variable {Crec}

theorem allRowsR_of_hardg {γ : ℝ} (hγ : (F).InRange γ) (hh : (HardResidualBoundRg Crec) P γ) :
    (AllRowsBitsBoundRg Crec) P γ := by
  intro L ω j i t hf τ hτ
  have he := easyBitsR_le_gradeg (Crec := Crec) (P := P) (q := QUConst.qStar) (i := i) (t := t) hγ hf hτ
  obtain ⟨fl, hs, hfl⟩ := allRowBitsR_splitg (Crec := Crec) (P := P) (q := QUConst.qStar) (i := i) (t := t) hγ hf hτ
  have h := hh L ω j i t hf τ hτ
  omega

theorem flowRg {γ : ℝ} (hγ : (F).InRange γ) (hb : (AllRowsBitsBoundRg Crec) P γ)
    (hw : (LabelBoundRg Crec) P QUConst.qStar γ 35000) : FlowBC (toLExpR (Ysel γ)) (cBXg Crec QUConst.qStar) := by
  intro L ω j i t hf τ hτ
  let n := grade F γ ω L j i
  let T := (toLExpR (Ysel γ)).code L ω j i t τ
  have hcut := yRuleF3COG_cutg (Crec := Crec) (P := P) (q := QUConst.qStar) γ
  have href : τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t := by
    have h := survivors_of_cut (Yref γ) L ω j i t (Ysel γ) hcut
    rw [ltsC_F3, ltsC_F3] at h
    rw [ltsC_R] at hτ
    rw [← h]
    exact hτ
  have hrefR : τ ∈ ltsC (toLExpR (Yref γ)) L ω j i t := by rw [ltsC_R]; exact href
  have hop : (QPT2Code.compile T.flow).length ≤ 5699 * n := by
    show (QPT2Code.compile (toTermF3 (cellsR F γ L ω j i t (YRuleC.cut (Ysel γ) L ω j i t)) _ _ _ _ _
      (toL τ)).flow).length ≤ _
    rw [hcut]
    exact opsR_le_gradeg hγ i t hf href _ _ _ _ _
  have hbit : ((QPT2Code.compile T.flow).map fbits).sum ≤ 50000 * n :=
    (term_writtenBits_leR (Yref γ) L ω j i t τ (Ysel γ) hcut).trans (hb L ω j i t hf τ hrefR)
  have hwin : ((QPT2Code.compile T.flow).map wlen).sum = 2 * termLabelsR (Ysel γ) L ω j i t τ :=
    win_R _ _ _ _ _ _ τ
  rw [termLabelsR_of_cut (Yref γ) L ω j i t τ (Ysel γ) hcut] at hwin
  have hlab := hw L ω j i t hf τ hrefR
  obtain ⟨hcO, hcB, hcW⟩ := (QUConst.condQ_qStarg (Crec := Crec) P).flow_eq
  change ((QPT2Code.compile T.flow).length : ℝ) ≤ QUConst.qStar.cO * n ∧
    (((QPT2Code.compile T.flow).map fbits).sum : ℝ) ≤ QUConst.qStar.cB * n ∧
    (((QPT2Code.compile T.flow).map wlen).sum : ℝ) ≤ QUConst.qStar.cW * n
  rw [hcO, hcB, hcW]
  refine ⟨?_, ?_, ?_⟩
  · have h : (QPT2Code.compile T.flow).length ≤ 20000 * n := hop.trans (Nat.mul_le_mul_right _ (by decide))
    exact_mod_cast h
  · exact_mod_cast hbit
  · have h : ((QPT2Code.compile T.flow).map wlen).sum ≤ 70000 * n := by
      change _ ≤ _ * grade F γ ω L j i
      omega
    exact_mod_cast h

end QREnc
