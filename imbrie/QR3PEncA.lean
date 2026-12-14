import imbrie.QREBRotCQA
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXRec
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsC
import imbrie.QPGateCAsm
import imbrie.QPCodexCellRule
import imbrie.QREBRot
import imbrie.QREBRotCAsm
import imbrie.QREBRotCAsm2

/-! # QR3PEncA · the merged encoder generic in a cell map: the expansion and its pieces

Copy of `QREBRotCQA` (`toLExpPC`, `codeInjPC`, `fiberLenPC`, `recRowsPC`, `keptRows_perm_PC`, `wordFlow_PC`,
`fiber_eq_evalPC`, `keptPC_of_kept`, `fiber_of_physical_weightsPC`, `rowsPC_of_rows`, `dr_of_referencePC`,
`pivotsPC`) with `cellsR … (Y.cut …)` replaced by a **cell map** `cm`, which may depend on the labelling.
The only interface hypothesis is `CellInv cm` (two labellings of one shadow have equal cells), needed for
`toTermPC_inj`. Every name has the suffix `M`; namespace `QR3P.Gen`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPT2Cat QPT2Cover QPT2Code QPBXT QPBXTC
open QPBXTC.CLEx QPGateC
open QPCodex.CellRule

namespace QR3P.Gen
open QREBRot QREBRotC

/-- A **cell map**: the cells of a labelling of the root `(j, i, t)` at a cut. -/
abbrev CellMap (F : RuleFam) (γ : ℝ) : Type :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (_i : (St F γ ω L j).ord.idx) (_t : ShellIx (St F γ ω L j).aIdx)
    (_cut : Note L → Bool) (_ : CLEx L), Cells L

/-- **The interface hypothesis**: two labellings of one shadow have the same cells. -/
def CellInv {F : RuleFam} {γ : ℝ} (cm : CellMap F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx)
    (cut : Note L → Bool) (τ τ' : CLEx L),
    τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t) →
    τ' ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t) →
    cm L ω j i t cut τ = cm L ω j i t cut τ'

section Exp
variable {F : RuleFam} {γ : ℝ} (cm : CellMap F γ) (pw : Wr) (hWr : WrOK pw)

/-- **The gap-chained expansion along the cell map `cm`.** -/
def toLExpM (Y : YRuleC F γ) : LExpC F γ where
  lt := (toLExpC Y).lt
  code := fun L ω j i t τ =>
    toTermPC pw (cm L ω j i t (Y.cut L ω j i t) τ) (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => Y.keep L ω j i t τ σ) (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)

theorem ltsC_M (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) : ltsC (toLExpM cm pw Y) L ω j i t = ltsC (toLExpC Y) L ω j i t :=
  rfl

include hWr in
/-- **CODE-INJ-Q along `cm`.** -/
theorem codeInjM (hinv : CellInv cm) (Y : YRuleC F γ) (L : ℕ) (ω : Disorder)
    (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) :
    ((toLExpM cm pw Y).lt L ω j i t).Nodup ∧
      ∀ τ ∈ (toLExpM cm pw Y).lt L ω j i t, ∀ τ' ∈ (toLExpM cm pw Y).lt L ω j i t,
        (toLExpM cm pw Y).code L ω j i t τ = (toLExpM cm pw Y).code L ω j i t τ' → τ = τ' := by
  refine ⟨QPBXLabInj.nodup_labelingsC _ _, fun τ hτ τ' hτ' h => ?_⟩
  have hc := hinv L ω j i t (Y.cut L ω j i t) τ τ' hτ hτ'
  have h' : toTermPC pw (cm L ω j i t (Y.cut L ω j i t) τ) (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => Y.keep L ω j i t τ σ) (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ) =
      toTermPC pw (cm L ω j i t (Y.cut L ω j i t) τ') (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => Y.keep L ω j i t τ' σ) (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t)
      (toL τ') := h
  rw [← hc] at h'
  exact toTermPC_inj pw hWr _ _ _ _ _ _ _ _ _ _ τ τ' hτ hτ' h'

include hWr in
theorem fiberLenM (hinv : CellInv cm) (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (T : Term) :
    ((ltsC (toLExpM cm pw Y) L ω j i t).filter
      fun τ => decide ((toLExpM cm pw Y).code L ω j i t τ = T)).length ≤ 1 := by
  obtain ⟨hnd, hinj⟩ := codeInjM cm pw hWr hinv Y L ω j i t
  refine QPBXLab.length_le_one_of_eq _ ((hnd.filter _).filter _) ?_
  intro a ha b hb
  obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
  obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
  have hca : (toLExpM cm pw Y).code L ω j i t a = T := by simpa using ha2
  have hcb : (toLExpM cm pw Y).code L ω j i t b = T := by simpa using hb2
  exact hinj a (List.mem_filter.mp ha1).1 b (List.mem_filter.mp hb1).1 (hca.trans hcb.symm)

include hWr in
/-- **REC-Q along `cm`.** -/
theorem recRowsM (Y : YRuleC F γ) {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t)) :
    (QPBX.keptRows F γ L ω j i ((toLExpM cm pw Y).code L ω j i t τ)).Perm
      (keptRowsOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ)
        (toL τ)) :=
  recRowsPC_root pw hWr F γ L ω j i t (Y.cut L ω j i t) _ _ (pivRC Y L ω j i t) τ hτ

include hWr in
theorem keptRows_perm_M (Y : YRuleC F γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}
    (hτ : τ ∈ ltsC (toLExpM cm pw Y) L ω j i t) :
    (QPBX.keptRows F γ L ω j i ((toLExpM cm pw Y).code L ω j i t τ)).Perm
      (QPBX.keptRows F γ L ω j i ((toLExpC Y).code L ω j i t τ)) := by
  have hτl : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t) :=
    (List.mem_filter.mp hτ).1
  have h2 := hRecRowsCC F γ L ω j i t (Y.cut L ω j i t)
    (fun σ _ => Y.keep L ω j i t τ σ) (pivRC Y L ω j i t) τ hτl
  exact (recRowsM cm pw hWr Y hτl).trans h2.symm

include hWr in
theorem wordFlow_M (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) :
    QPBXW3.WordFlow ((toLExpM cm pw Y).code L ω j i t τ).flow :=
  wordFlow_toTermPC pw hWr _ _ _ _ _ _ _

end Exp

section Pieces
variable {F : RuleFam} {γ : ℝ} {Y : YRuleC F γ} (cm : CellMap F γ) (pw : Wr) (hWr : WrOK pw)
include hWr

theorem fiber_eq_evalM (hinv : CellInv cm) {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} {T : Term} {τ : CLEx L}
    (hτ : τ ∈ ltsC (toLExpM cm pw Y) L ω j i t)
    (hc : (toLExpM cm pw Y).code L ω j i t τ = T) :
    fiberC (toLExpM cm pw Y) L ω j i t T = lEvalC τ := by
  let ts := (ltsC (toLExpM cm pw Y) L ω j i t).filter
    fun a => decide ((toLExpM cm pw Y).code L ω j i t a = T)
  have hm : τ ∈ ts := List.mem_filter.mpr ⟨hτ, decide_eq_true hc⟩
  have hle : ts.length ≤ 1 := fiberLenM cm pw hWr hinv Y L ω j i t T
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (le_antisymm hle (List.length_pos_of_mem hm))
  have hat : τ = a := by simpa [ha] using hm
  change (ts.map lEvalC).sum = _
  simp [ha, hat]

theorem keptM_of_kept (hK : KeptStmtC Y) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpM cm pw Y) L ω j i t) :
    QPBXY.rowsAll (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ) ≤
      QPBX.keptFac F γ L ω j i ((toLExpM cm pw Y).code L ω j i t τ) *
        QPBXY.eFac F γ (ersYC Y L ω j i t τ) := by
  rw [QPBXLab.keptFac_perm (keptRows_perm_M cm pw hWr Y hτ)]
  exact hK L ω j i t hf τ hτ

theorem fiber_of_physical_weightsM (hinv : CellInv cm) {c : QPBX.Consts} {K Cw ρw : ℝ}
    (hK : 0 ≤ K) (hS : StructStmtC Y K) (hR : KeptStmtC Y)
    (hW : QPBXTCWeight.WeightStmtC0 Y K Cw ρw) (hB : BudgetStmtC Y c)
    (hC : Cw ≤ c.Cbx) (hρ : ρw ≤ c.ρ)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1)
    (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1) (hκ : 0 ≤ (F.P γ).κ) :
    FiberBC (toLExpM cm pw Y) c := by
  intro L ω j i t hf T hT
  obtain ⟨τ, hτ, hc⟩ := mem_codesC _ _ _ _ _ _ hT
  rw [fiber_eq_evalM cm pw hWr hinv hτ hc]
  let n : ℝ := grade F γ ω L j i
  let M := Weak.tM (F.Pr γ ω) (St F γ ω L j) i t
  let E := (F.P γ).ε ^ (n - ρw * n)
  let ers := ersYC Y L ω j i t τ
  let kf := QPBX.keptFac F γ L ω j i T
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hE : 0 < E := Real.rpow_pos_of_pos hε0 _
  have hkf : 0 ≤ kf := QPBXY.keptFac_nonneg F γ L ω j i T
  have her : 0 ≤ QPBXY.eFac F γ ers := QPBXY.eFac_nonneg hε0 hτ0 _
  have hrow := keptM_of_kept cm pw hWr hR hf hτ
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

theorem rowsM_of_rows (h : RowsStmtC Y) : RowsBC (toLExpM cm pw Y) := by
  intro L ω j i t hf τ hτ r hr
  exact h L ω j i t hf τ hτ r ((keptRows_perm_M cm pw hWr Y hτ).subset hr)

theorem dr_of_referenceM {T2 : T2Par} (h : DRStmtCG T2 Y) : DRBCG T2 (toLExpM cm pw Y) := by
  intro L ω j i t hf τ hτ
  let T := (toLExpC Y).code L ω j i t τ
  let T' := (toLExpM cm pw Y).code L ω j i t τ
  refine drPermG T2 F γ L _ _ (toClass (QPBX.recSt F γ L ω j i T))
    (toClass (QPBX.recSt F γ L ω j i T')) ?_ ?_ ?_ (keptRows_perm_M cm pw hWr Y hτ).symm
    (h L ω j i t hf τ hτ)
  · change (QPBX.recSt _ _ _ _ _ _ T).mask = (QPBX.recSt _ _ _ _ _ _ T').mask
    rw [QUBxRowsRef.recSt_mask, QUBxRowsRef.recSt_mask]
  · change (QPBX.recSt _ _ _ _ _ _ T).hist = (QPBX.recSt _ _ _ _ _ _ T').hist
    rw [QUBxRowsRef.recSt_hist, QUBxRowsRef.recSt_hist]
  · change (QPBX.recSt _ _ _ _ _ _ T).piv = (QPBX.recSt _ _ _ _ _ _ T').piv
    rw [QUBxRowsRef.recSt_piv, QUBxRowsRef.recSt_piv]
    rfl

theorem pivotsM (T2 : T2Par) (Y : YRuleC F γ) : PivBC T2 (toLExpM cm pw Y) := by
  intro L ω j i t _ τ _ b hb q hq hqB
  let T := (toLExpM cm pw Y).code L ω j i t τ
  change b ∈ (QPBX.recSt F γ L ω j i T).piv at hb
  rw [QUBxRowsRef.recSt_piv] at hb
  have hb' : (pivRC Y L ω j i t b) = true := (List.mem_filter.mp hb).2
  simp only [pivRC, Bool.and_eq_true, decide_eq_true_eq] at hb'
  change q ∈ I1OpRun.birthsAt (QPBX.recSt F γ L ω j i T).hist b.k at hq
  rw [QUBxRowsRef.recSt_hist] at hq
  rw [QUBxRowsRef.locBox_eq]
  exact hb'.2 q hq hqB

end Pieces

end QR3P.Gen
