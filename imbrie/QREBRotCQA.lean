import imbrie.QREBRotCAsm2
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXRec
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsC
import imbrie.QPGateCAsm
import imbrie.QREncCells
import imbrie.QREBRot

/-! # QREBRotCQA · W1-M: the expansion `toLExpPC pw Y` and its pieces

Copy of `QREBRotQA` §1-§2 for the code `toTermPC pw` (any writer `pw` with `WrOK pw`; `pw = chainP`
is the merged code, `pw = portsG` is `toTermF3C`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX QPRun QPT2Cat QPT2Cover QPT2Code QPBXT QPBXTC CLEx
open QPGateC QREnc

namespace QREBRotC
open QREBRot

variable (pw : Wr) (hWr : WrOK pw)
include hWr

section Exp
variable {F : RuleFam} {γ : ℝ}

/-- **The gap-chained expansion**: the labellings of `toLExpC Y`, coded by `toTermQ` along the
revised cells. -/
def toLExpPC (pw : Wr) (Y : YRuleC F γ) : LExpC F γ where
  lt := (toLExpC Y).lt
  code := fun L ω j i t τ =>
    toTermPC pw (cellsR F γ L ω j i t (Y.cut L ω j i t)) (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => Y.keep L ω j i t τ σ) (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)

/-- **CODE-INJ-Q**: the gap-chained code is injective on the labellings of every root. -/
theorem codeInjPC (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) :
    ((toLExpPC pw Y).lt L ω j i t).Nodup ∧
      ∀ τ ∈ (toLExpPC pw Y).lt L ω j i t, ∀ τ' ∈ (toLExpPC pw Y).lt L ω j i t,
        (toLExpPC pw Y).code L ω j i t τ = (toLExpPC pw Y).code L ω j i t τ' → τ = τ' :=
  ⟨QPBXLabInj.nodup_labelingsC _ _, fun τ hτ τ' hτ' h =>
    toTermPC_inj pw hWr _ _ _ _ _ _ _ _ _ _ τ τ' hτ hτ' h⟩

/-- **FIBER-LEN-Q at `C_f = 0`.** -/
theorem fiberLenPC (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (T : Term) :
    ((ltsC (toLExpPC pw Y) L ω j i t).filter
      fun τ => decide ((toLExpPC pw Y).code L ω j i t τ = T)).length ≤ 1 := by
  obtain ⟨hnd, hinj⟩ := codeInjPC pw hWr Y L ω j i t
  refine QPBXLab.length_le_one_of_eq _ ((hnd.filter _).filter _) ?_
  intro a ha b hb
  obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
  obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
  have hca : (toLExpPC pw Y).code L ω j i t a = T := by simpa using ha2
  have hcb : (toLExpPC pw Y).code L ω j i t b = T := by simpa using hb2
  exact hinj a (List.mem_filter.mp ha1).1 b (List.mem_filter.mp hb1).1 (hca.trans hcb.symm)

/-- **REC-Q.** -/
theorem recRowsPC (Y : YRuleC F γ) {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t)) :
    (QPBX.keptRows F γ L ω j i ((toLExpPC pw Y).code L ω j i t τ)).Perm
      (keptRowsOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ)
        (toL τ)) :=
  recRowsPC_root pw hWr F γ L ω j i t (Y.cut L ω j i t) _ _ (pivRC Y L ω j i t) τ hτ

theorem keptRows_perm_PC (Y : YRuleC F γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}
    (hτ : τ ∈ ltsC (toLExpPC pw Y) L ω j i t) :
    (QPBX.keptRows F γ L ω j i ((toLExpPC pw Y).code L ω j i t τ)).Perm
      (QPBX.keptRows F γ L ω j i ((toLExpC Y).code L ω j i t τ)) := by
  have hτl : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t) :=
    (List.mem_filter.mp hτ).1
  have h2 := hRecRowsCC F γ L ω j i t (Y.cut L ω j i t)
    (fun σ _ => Y.keep L ω j i t τ σ) (pivRC Y L ω j i t) τ hτl
  exact (recRowsPC pw hWr Y hτl).trans h2.symm

theorem wordFlow_PC (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) :
    QPBXW3.WordFlow ((toLExpPC pw Y).code L ω j i t τ).flow :=
  wordFlow_toTermPC pw hWr _ _ _ _ _ _ _

end Exp

/-! ## 2. Weights, rows, pivots and certificates through decoding (copy of `QREncAsm` §1) -/

section Pieces
variable {F : RuleFam} {γ : ℝ} {Y : YRuleC F γ}

theorem fiber_eq_evalPC {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} {T : Term} {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpPC pw Y) L ω j i t)
    (hc : (toLExpPC pw Y).code L ω j i t τ = T) :
    fiberC (toLExpPC pw Y) L ω j i t T = lEvalC τ := by
  let ts := (ltsC (toLExpPC pw Y) L ω j i t).filter fun a => decide ((toLExpPC pw Y).code L ω j i t a = T)
  have hm : τ ∈ ts := List.mem_filter.mpr ⟨hτ, decide_eq_true hc⟩
  have hle : ts.length ≤ 1 := fiberLenPC pw hWr Y L ω j i t T
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (le_antisymm hle (List.length_pos_of_mem hm))
  have hat : τ = a := by simpa [ha] using hm
  change (ts.map lEvalC).sum = _
  simp [ha, hat]

theorem keptPC_of_kept (hK : KeptStmtC Y) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpPC pw Y) L ω j i t) :
    QPBXY.rowsAll (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ) ≤
      QPBX.keptFac F γ L ω j i ((toLExpPC pw Y).code L ω j i t τ) *
        QPBXY.eFac F γ (ersYC Y L ω j i t τ) := by
  rw [QPBXLab.keptFac_perm (keptRows_perm_PC pw hWr Y hτ)]
  exact hK L ω j i t hf τ hτ

theorem fiber_of_physical_weightsPC {c : QPBX.Consts} {K Cw ρw : ℝ}
    (hK : 0 ≤ K) (hS : StructStmtC Y K) (hR : KeptStmtC Y)
    (hW : QPBXTCWeight.WeightStmtC0 Y K Cw ρw) (hB : BudgetStmtC Y c)
    (hC : Cw ≤ c.Cbx) (hρ : ρw ≤ c.ρ)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1)
    (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1) (hκ : 0 ≤ (F.P γ).κ) :
    FiberBC (toLExpPC pw Y) c := by
  intro L ω j i t hf T hT
  obtain ⟨τ, hτ, hc⟩ := mem_codesC _ _ _ _ _ _ hT
  rw [fiber_eq_evalPC pw hWr hτ hc]
  let n : ℝ := grade F γ ω L j i
  let M := Weak.tM (F.Pr γ ω) (St F γ ω L j) i t
  let E := (F.P γ).ε ^ (n - ρw * n)
  let ers := ersYC Y L ω j i t τ
  let kf := QPBX.keptFac F γ L ω j i T
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hE : 0 < E := Real.rpow_pos_of_pos hε0 _
  have hkf : 0 ≤ kf := QPBXY.keptFac_nonneg F γ L ω j i T
  have her : 0 ≤ QPBXY.eFac F γ ers := QPBXY.eFac_nonneg hε0 hτ0 _
  have hrow := keptPC_of_kept pw hWr hR hf hτ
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

theorem rowsPC_of_rows (h : RowsStmtC Y) : RowsBC (toLExpPC pw Y) := by
  intro L ω j i t hf τ hτ r hr
  exact h L ω j i t hf τ hτ r ((keptRows_perm_PC pw hWr Y hτ).subset hr)

theorem dr_of_referencePC {T2 : T2Par} (h : DRStmtCG T2 Y) : DRBCG T2 (toLExpPC pw Y) := by
  intro L ω j i t hf τ hτ
  let T := (toLExpC Y).code L ω j i t τ
  let T' := (toLExpPC pw Y).code L ω j i t τ
  refine drPermG T2 F γ L _ _ (toClass (QPBX.recSt F γ L ω j i T))
    (toClass (QPBX.recSt F γ L ω j i T')) ?_ ?_ ?_ (keptRows_perm_PC pw hWr Y hτ).symm
    (h L ω j i t hf τ hτ)
  · change (QPBX.recSt _ _ _ _ _ _ T).mask = (QPBX.recSt _ _ _ _ _ _ T').mask
    rw [QUBxRowsRef.recSt_mask, QUBxRowsRef.recSt_mask]
  · change (QPBX.recSt _ _ _ _ _ _ T).hist = (QPBX.recSt _ _ _ _ _ _ T').hist
    rw [QUBxRowsRef.recSt_hist, QUBxRowsRef.recSt_hist]
  · change (QPBX.recSt _ _ _ _ _ _ T).piv = (QPBX.recSt _ _ _ _ _ _ T').piv
    rw [QUBxRowsRef.recSt_piv, QUBxRowsRef.recSt_piv]
    rfl

theorem pivotsPC (T2 : T2Par) (Y : YRuleC F γ) : PivBC T2 (toLExpPC pw Y) := by
  intro L ω j i t _ τ _ b hb q hq hqB
  let T := (toLExpPC pw Y).code L ω j i t τ
  change b ∈ (QPBX.recSt F γ L ω j i T).piv at hb
  rw [QUBxRowsRef.recSt_piv] at hb
  have hb' : (pivRC Y L ω j i t b) = true := (List.mem_filter.mp hb).2
  simp only [pivRC, Bool.and_eq_true, decide_eq_true_eq] at hb'
  change q ∈ I1OpRun.birthsAt (QPBX.recSt F γ L ω j i T).hist b.k at hq
  rw [QUBxRowsRef.recSt_hist] at hq
  rw [QUBxRowsRef.locBox_eq]
  exact hb'.2 q hq hqB

end Pieces


end QREBRotC
