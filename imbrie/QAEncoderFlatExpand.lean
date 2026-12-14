import imbrie.QAEncoderFlatRows
import imbrie.QAEncoderFlatPlan
import imbrie.QAEncoderFlatRecover
import imbrie.QREBRotCAsm2

/-! The packed expansion has the original physical weights, pivots,
and row estimates. The packed shadow recovers the
original labels uniquely. -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel PX

namespace QAEncoder.Flat

section Exp
variable {F : QPRun.RuleFam} {γ : ℝ} (pw : QREBRot.Wr) (hWr : QREBRotC.WrOK pw)

/-- **The gap-chained expansion of a packed record.** -/
def expansion (Y : QPBXTC.YRuleC F γ) : QPBXTC.LExpC F γ where
  lt := (QPBXTC.toLExpC Y).lt
  code := fun L ω j i t τ =>
    QREBRotC.toTermPC pw (cells τ) (QPBXT.plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => Y.keep L ω j i t τ σ) (CD.lo (QPT2Cover.key F γ ω L j i) + 1) (QPBXTC.pivRC Y L ω j i t) (QPBXTC.CLEx.toL (slim τ))

theorem survivors (Y : QPBXTC.YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (QPT2Cover.St F γ ω L j).ord.idx)
    (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx) : QPBXTC.ltsC (expansion pw Y) L ω j i t = QPBXTC.ltsC (QPBXTC.toLExpC Y) L ω j i t :=
  rfl

include hWr in
/-- **CODE-INJ-Q along the packed code.** -/
theorem injective (Y : QPBXTC.YRuleC F γ) (L : ℕ) (ω : Disorder)
    (j : ℕ) (i : (QPT2Cover.St F γ ω L j).ord.idx) (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx) :
    ((expansion pw Y).lt L ω j i t).Nodup ∧
      ∀ τ ∈ (expansion pw Y).lt L ω j i t, ∀ τ' ∈ (expansion pw Y).lt L ω j i t,
        (expansion pw Y).code L ω j i t τ = (expansion pw Y).code L ω j i t τ' → τ = τ' := by
  refine ⟨QPBXLabInj.nodup_labelingsC _ _, fun τ hτ τ' hτ' h => ?_⟩
  have ha : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (Y.cut L ω j i t)) (QPBXTC.texShellAtC F γ ω L j i t) := hτ
  have hb : τ' ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (Y.cut L ω j i t)) (QPBXTC.texShellAtC F γ ω L j i t) := hτ'
  have hs := same _ _ τ τ' ha hb (Thread.physical_slots ha) (Thread.physical_slots hb)
  exact hs.decode pw hWr (QPBXT.plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
    (fun σ _ => Y.keep L ω j i t τ σ) (fun σ _ => Y.keep L ω j i t τ' σ)
    (CD.lo (QPT2Cover.key F γ ω L j i) + 1) (QPBXTC.pivRC Y L ω j i t) (QPBXTC.pivRC Y L ω j i t) h

include hWr in
theorem fiberLenM (Y : QPBXTC.YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (QPT2Cover.St F γ ω L j).ord.idx) (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx) (T : QPT2Code.Term) :
    ((QPBXTC.ltsC (expansion pw Y) L ω j i t).filter
      fun τ => decide ((expansion pw Y).code L ω j i t τ = T)).length ≤ 1 := by
  obtain ⟨hnd, hinj⟩ := injective pw hWr Y L ω j i t
  refine QPBXLab.length_le_one_of_eq _ ((hnd.filter _).filter _) ?_
  intro a ha b hb
  obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
  obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
  have hca : (expansion pw Y).code L ω j i t a = T := of_decide_eq_true ha2
  have hcb : (expansion pw Y).code L ω j i t b = T := of_decide_eq_true hb2
  exact hinj a (List.mem_filter.mp ha1).1 b (List.mem_filter.mp hb1).1 (hca.trans hcb.symm)

include hWr in
/-- **REC-Q along the packed code.** -/
theorem recRowsM (Y : QPBXTC.YRuleC F γ) {L : ℕ} {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L}
    (hτ : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (Y.cut L ω j i t)) (QPBXTC.texShellAtC F γ ω L j i t)) :
    (QPBX.keptRows F γ L ω j i ((expansion pw Y).code L ω j i t τ)).Perm
      (QPBXT.keptRowsOf (QPBXT.plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ)
        (QPBXTC.CLEx.toL τ)) :=
  by
    have hl := QPBXTC.clok_labelingsC_root (Y.cut L ω j i t) F γ ω j i t τ hτ
    rw [← kept _ _ τ]
    exact recover pw hWr F γ L ω j i t (cells τ) (fun σ _ => Y.keep L ω j i t τ σ)
      (QPBXTC.pivRC Y L ω j i t) (slim τ) (QPBXTC.lok_toL _ (sound hl))

include hWr in
theorem keptRows_perm_M (Y : QPBXTC.YRuleC F γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (QPT2Cover.St F γ ω L j).ord.idx} {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L}
    (hτ : τ ∈ QPBXTC.ltsC (expansion pw Y) L ω j i t) :
    (QPBX.keptRows F γ L ω j i ((expansion pw Y).code L ω j i t τ)).Perm
      (QPBX.keptRows F γ L ω j i ((QPBXTC.toLExpC Y).code L ω j i t τ)) := by
  have hτl : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (Y.cut L ω j i t)) (QPBXTC.texShellAtC F γ ω L j i t) :=
    (List.mem_filter.mp hτ).1
  have h2 := QPBXTC.hRecRowsCC F γ L ω j i t (Y.cut L ω j i t)
    (fun σ _ => Y.keep L ω j i t τ σ) (QPBXTC.pivRC Y L ω j i t) τ hτl
  exact (recRowsM pw hWr Y hτl).trans h2.symm

include hWr in
theorem wordFlow_M (Y : QPBXTC.YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (QPT2Cover.St F γ ω L j).ord.idx)
    (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx) (τ : QPBXTC.CLEx L) :
    QPBXW3.WordFlow ((expansion pw Y).code L ω j i t τ).flow :=
  QREBRotC.wordFlow_toTermPC pw hWr _ _ _ _ _ _ _

end Exp

section Pieces
variable {F : QPRun.RuleFam} {γ : ℝ} {Y : QPBXTC.YRuleC F γ} (pw : QREBRot.Wr) (hWr : QREBRotC.WrOK pw)
include hWr

theorem fiber_eq_evalM {L : ℕ} {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {T : QPT2Code.Term} {τ : QPBXTC.CLEx L}
    (hτ : τ ∈ QPBXTC.ltsC (expansion pw Y) L ω j i t)
    (hc : (expansion pw Y).code L ω j i t τ = T) :
    QPBXTC.fiberC (expansion pw Y) L ω j i t T = QPBXTC.CLEx.lEvalC τ := by
  let ts := (QPBXTC.ltsC (expansion pw Y) L ω j i t).filter
    fun a => decide ((expansion pw Y).code L ω j i t a = T)
  have hm : τ ∈ ts := List.mem_filter.mpr ⟨hτ, decide_eq_true hc⟩
  have hle : ts.length ≤ 1 := fiberLenM pw hWr Y L ω j i t T
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (le_antisymm hle (List.length_pos_of_mem hm))
  have hat : τ = a := by simpa [ha] using hm
  change (ts.map QPBXTC.CLEx.lEvalC).sum = _
  simp [ha, hat]

theorem keptM_of_kept (hK : QPBXTC.KeptStmtC Y) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (QPT2Cover.St F γ ω L j).ord.idx} {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} (hf : QPT2Cover.CapFail F γ L ω j i t)
    {τ : QPBXTC.CLEx L} (hτ : τ ∈ QPBXTC.ltsC (expansion pw Y) L ω j i t) :
    QPBXY.rowsAll (QPBXT.plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (QPBXTC.CLEx.toL τ) ≤
      QPBX.keptFac F γ L ω j i ((expansion pw Y).code L ω j i t τ) *
        QPBXY.eFac F γ (QPBXTC.ersYC Y L ω j i t τ) := by
  rw [QPBXLab.keptFac_perm (keptRows_perm_M pw hWr Y hτ)]
  exact hK L ω j i t hf τ hτ

theorem fiber_of_physical_weightsM {c : QPBX.Consts} {K Cw ρw : ℝ}
    (hK : 0 ≤ K) (hS : QPBXTC.StructStmtC Y K) (hR : QPBXTC.KeptStmtC Y)
    (hW : QPBXTCWeight.WeightStmtC0 Y K Cw ρw) (hB : QPBXTC.BudgetStmtC Y c)
    (hC : Cw ≤ c.Cbx) (hρ : ρw ≤ c.ρ)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1)
    (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1) (hκ : 0 ≤ (F.P γ).κ) :
    QPBXTC.FiberBC (expansion pw Y) c := by
  intro L ω j i t hf T hT
  obtain ⟨τ, hτ, hc⟩ := QPBXTC.mem_codesC _ _ _ _ _ _ hT
  rw [fiber_eq_evalM pw hWr hτ hc]
  let n : ℝ := QPT2Cover.grade F γ ω L j i
  let M := Weak.tM (F.Pr γ ω) (QPT2Cover.St F γ ω L j) i t
  let E := (F.P γ).ε ^ (n - ρw * n)
  let ers := QPBXTC.ersYC Y L ω j i t τ
  let kf := QPBX.keptFac F γ L ω j i T
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hE : 0 < E := Real.rpow_pos_of_pos hε0 _
  have hkf : 0 ≤ kf := QPBXY.keptFac_nonneg F γ L ω j i T
  have her : 0 ≤ QPBXY.eFac F γ ers := QPBXY.eFac_nonneg hε0 hτ0 _
  have hrow := keptM_of_kept pw hWr hR hf hτ
  rw [hc] at hrow
  have hw0 := QPBXY.wN_nonneg hK (QPBXTC.CLEx.toL τ)
  have hw : QPBXY.wN K (QPBXTC.CLEx.toL τ) ≤ M * Real.exp (Cw * n) * E := hW L ω j i t hf τ hτ
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left (hw0.trans hw) hE) (Real.exp_pos _)
  have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC hn)
  have hmajor := hw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hM) hE.le)
  have hub := QPBXA.perTerm_le_ubound c (i := i) (t := t) hε0 hε1 hτ0 hτ1 hκ hM (ρw * n) ers
    (mul_le_mul_of_nonneg_right hρ hn) (hB L ω j i t τ).1 (hB L ω j i t τ).2
  calc
    ‖QPBXTC.CLEx.lEvalC τ‖ ≤ QPBXY.wN K (QPBXTC.CLEx.toL τ) * QPBXY.rowsAll (QPBXT.plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
        (QPBXTC.CLEx.toL τ) := hS L ω j i t hf τ hτ
    _ ≤ QPBXY.wN K (QPBXTC.CLEx.toL τ) * (kf * QPBXY.eFac F γ ers) := mul_le_mul_of_nonneg_left hrow hw0
    _ ≤ (M * Real.exp (c.Cbx * n) * E) * (kf * QPBXY.eFac F γ ers) :=
      mul_le_mul_of_nonneg_right hmajor (mul_nonneg hkf her)
    _ = (M * Real.exp (c.Cbx * n) * E * QPBXY.eFac F γ ers) * kf := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hub hkf

theorem rowsM_of_rows (h : QPBXTC.RowsStmtC Y) : QPBXTC.RowsBC (expansion pw Y) := by
  intro L ω j i t hf τ hτ r hr
  exact h L ω j i t hf τ hτ r ((keptRows_perm_M pw hWr Y hτ).subset hr)

theorem pivotsM (T2 : QPT2Cat.T2Par) (Y : QPBXTC.YRuleC F γ) : QPBXTC.PivBC T2 (expansion pw Y) := by
  have _ := hWr
  intro L ω j i t _ τ _ b hb q hq hqB
  let T := (expansion pw Y).code L ω j i t τ
  change b ∈ (QPBX.recSt F γ L ω j i T).piv at hb
  rw [QUBxRowsRef.recSt_piv] at hb
  have hb' : (QPBXTC.pivRC Y L ω j i t b) = true := (List.mem_filter.mp hb).2
  simp only [QPBXTC.pivRC, Bool.and_eq_true, decide_eq_true_eq] at hb'
  change q ∈ I1OpRun.birthsAt (QPBX.recSt F γ L ω j i T).hist b.k at hq
  rw [QUBxRowsRef.recSt_hist] at hq
  rw [QUBxRowsRef.locBox_eq]
  exact hb'.2 q hq hqB

end Pieces

end QAEncoder.Flat
