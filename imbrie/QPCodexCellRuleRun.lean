import imbrie.QPCodexCellRuleClock
import imbrie.QPCodexCellRule
import imbrie.QPBXEncGRec
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsC
import imbrie.QPBXEncF
import imbrie.QPBXEncFRun
import imbrie.QPBXEncG

/-! # The cell rule on actual labelled roots
The physical trace supplies the clock. The code at that position uses the
union of the cells born at the recorded step. Row recovery, injectivity and
the consequences below use the original theorems for arbitrary guides. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPT2Cat QPT2Cover QPT2Code QPBXT
open QPBXTC CLEx QPBXEncF QPBXEncG

namespace QPCodex.CellRule

section Physical
variable (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (cut : Note L → Bool)

/-- Clock at a shadow position of the actual root. -/
def physicalClock : Clocks :=
  clockAt cut (texShellAtC F γ ω L j i t) (rotationTrace_texShellAtC F γ ω L j i t)

/-- Union of the new cells at the recorded rotation step. -/
def physicalCells : Cells L := fun p =>
  ((physicalClock F γ L ω j i t cut p).map (newCells F γ ω L)).getD ∅

/-- Each exposed rotation of every labelling gets the physical cells of its
own step. Identical rotations at different times can therefore have different cells. -/
theorem rotation_at_position {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t))
    (p : List ℕ) {V : Op L} {S : Finset (Fin L)} {z z' : Config L} {a : LEx L}
    (hp : atP (toL τ) p = some (.un (.conj V) S z z' a)) :
    ∃ s < j, physicalClock F γ L ω j i t cut p = some s ∧ V = runRotation F γ ω L s ∧
      physicalCells F γ L ω j i t cut p = newCells F γ ω L s := by
  let tr := rotationTrace_texShellAtC F γ ω L j i t
  have hm := matches_clockAt (stdPlanC cut) _ tr τ hτ
  obtain ⟨s, hs, hV⟩ := Matches.at_rotation _ _ p V S z z' a hm hp
  refine ⟨s, clockAt_lt cut _ tr p s hs, hs, hV, ?_⟩
  have hs' : physicalClock F γ L ω j i t cut p = some s := hs
  simp [physicalCells, hs']

end Physical

section Exp
variable {F : RuleFam} {γ : ℝ}

/-- **The connector-exposing expansion of a rule, coded by the rule-3 encoder.** -/
def toLExpF3 (Y : YRuleC F γ) : LExpC F γ where
  lt := (toLExpC Y).lt
  code := fun L ω j i t τ =>
    toTermF3 (physicalCells F γ L ω j i t (Y.cut L ω j i t)) (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ)
      (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)

theorem ltsC_F3 (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) : ltsC (toLExpF3 Y) L ω j i t = ltsC (toLExpC Y) L ω j i t :=
  rfl

end Exp

/-! ## 2. REC-F3 -/

/-- **REC-F3 (frozen form)**: as `QPBXEncF.RecRowsFStmt` at `toTermF3`. -/
def RecRowsF3Stmt : Prop :=
  ∀ (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (cut : Note L → Bool) (keep : SInfo L → KRow → Bool)
    (piv : PX.FH.BirthRec → Bool),
    ∀ τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t),
      (QPBX.keptRows F γ L ω j i
          (toTermF3 (physicalCells F γ L ω j i t cut) (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (CD.lo (key F γ ω L j i) + 1)
            piv (toL τ))).Perm
        (keptRowsOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (toL τ))

/-- **REC-F3 (proved).** -/
theorem recRowsF3 : RecRowsF3Stmt := by
  intro F γ L ω j i t cut keep piv τ hτ
  rw [toTermF3_eq_G]
  exact QPBXEncFRec.recRowsG F γ L ω j i t cut keep piv τ hτ _

/-! ## 3. CODE-INJ-F3 and FIBER-LEN-F3 -/

section Code
variable {F : RuleFam} {γ : ℝ}

/-- **CODE-INJ-F3** (frozen form). -/
def CodeInjF3Stmt (Y : YRuleC F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ((toLExpF3 Y).lt L ω j i t).Nodup ∧
        ∀ τ ∈ (toLExpF3 Y).lt L ω j i t, ∀ τ' ∈ (toLExpF3 Y).lt L ω j i t,
          (toLExpF3 Y).code L ω j i t τ = (toLExpF3 Y).code L ω j i t τ' → τ = τ'

/-- **CODE-INJ-F3 (proved, every rule).** -/
theorem codeInjF3 (Y : YRuleC F γ) : CodeInjF3Stmt Y := by
  intro L ω j i t _
  refine ⟨QPBXLabInj.nodup_labelingsC _ _, ?_⟩
  intro τ hτ τ' hτ' h
  have hτ1 : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t) := hτ
  have hτ1' : τ' ∈ labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t) := hτ'
  have h1 := congrArg Term.flow h
  simp only [toLExpF3] at h1
  rw [toTermF3_eq_G, toTermF3_eq_G] at h1
  simp only [QPBXEncFRec.toTermG] at h1
  have h2 := (Flow.node.inj h1).2.2.1
  have hU : usubF (toL τ') = usubF (toL τ) := QPBXEncFInj.usubF_labelingsC _ _ τ' hτ1' τ hτ1
  rw [hU] at h2
  exact QPBXEncGRec.inj_any _ _ _ _ _ _ τ τ' hτ1 hτ1' _ _ _ _ h2

/-- **FIBER-LEN-F3** (frozen form). -/
def FiberLenF3Stmt (Y : YRuleC F γ) (Cf : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ T ∈ codesC (toLExpF3 Y) L ω j i t,
        ((((ltsC (toLExpF3 Y) L ω j i t).filter
          fun τ => decide ((toLExpF3 Y).code L ω j i t τ = T)).length : ℕ) : ℝ) ≤
          Real.exp (Cf * grade F γ ω L j i)

/-- **FIBER-LEN-F3 at `C_f = 0` (proved, every rule).** -/
theorem fiberLenF3 (Y : YRuleC F γ) : FiberLenF3Stmt Y 0 := by
  intro L ω j i t hf T _
  obtain ⟨hnd, hinj⟩ := codeInjF3 Y L ω j i t hf
  rw [zero_mul, Real.exp_zero]
  have hle : ((ltsC (toLExpF3 Y) L ω j i t).filter
      fun τ => decide ((toLExpF3 Y).code L ω j i t τ = T)).length ≤ 1 := by
    refine QPBXLab.length_le_one_of_eq _ ((hnd.filter _).filter _) ?_
    intro a ha b hb
    obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
    obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
    have hca : (toLExpF3 Y).code L ω j i t a = T := by simpa using ha2
    have hcb : (toLExpF3 Y).code L ω j i t b = T := by simpa using hb2
    exact hinj a (List.mem_filter.mp ha1).1 b (List.mem_filter.mp hb1).1 (hca.trans hcb.symm)
  exact_mod_cast hle

end Code

/-! ## 4. KEPT-F3, ROWS, DR at the rule-3 code -/

section Transfer
variable {F : RuleFam} {γ : ℝ}

/-- **KEPT-F3** (frozen form). -/
def KeptF3Stmt (Y : YRuleC F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpF3 Y) L ω j i t,
        QPBXY.rowsAll (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ) ≤
          QPBX.keptFac F γ L ω j i ((toLExpF3 Y).code L ω j i t τ) *
            QPBXY.eFac F γ (ersYC Y L ω j i t τ)

theorem keptRows_perm_F3 (Y : YRuleC F γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}
    (hτ : τ ∈ ltsC (toLExpF3 Y) L ω j i t) :
    (QPBX.keptRows F γ L ω j i ((toLExpF3 Y).code L ω j i t τ)).Perm
      (QPBX.keptRows F γ L ω j i ((toLExpC Y).code L ω j i t τ)) := by
  have hτl : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t) :=
    (List.mem_filter.mp hτ).1
  have h1 := recRowsF3 F γ L ω j i t (Y.cut L ω j i t) (fun σ _ => Y.keep L ω j i t τ σ)
    (pivRC Y L ω j i t) τ hτl
  have h2 := hRecRowsCC F γ L ω j i t (Y.cut L ω j i t)
    (fun σ _ => Y.keep L ω j i t τ σ) (pivRC Y L ω j i t) τ hτl
  exact h1.trans h2.symm

/-- **KEPT-F3 from KEPT.** -/
theorem keptF3_of_kept {Y : YRuleC F γ} (hK : KeptStmtC Y) : KeptF3Stmt Y := by
  intro L ω j i t hf τ hτ
  rw [QPBXLab.keptFac_perm (keptRows_perm_F3 Y hτ)]
  exact hK L ω j i t hf τ hτ

/-- **ROWS at the rule-3 code.** -/
theorem rowsF3_of_rows {Y : YRuleC F γ} (h : RowsStmtC Y) : RowsBC (toLExpF3 Y) := by
  intro L ω j i t hf τ hτ r hr
  exact h L ω j i t hf τ hτ r ((keptRows_perm_F3 Y hτ).subset hr)

/-- **DR at the rule-3 code.** -/
theorem drF3_of_dr (hP : QPBXLab.DRPermStmt) {T2 : T2Par} {Y : YRuleC F γ}
    (h : DRStmtC T2 Y) : DRBC T2 (toLExpF3 Y) := by
  intro L ω j i t hf τ hτ
  have h0 := h L ω j i t hf τ hτ
  set T := (toLExpC Y).code L ω j i t τ
  set T' := (toLExpF3 Y).code L ω j i t τ
  refine hP T2 F γ L _ _ (toClass (QPBX.recSt F γ L ω j i T)) (toClass (QPBX.recSt F γ L ω j i T'))
    ?_ ?_ ?_ ?_ h0
  · show (QPBX.recSt F γ L ω j i T).mask = (QPBX.recSt F γ L ω j i T').mask
    rw [QUBxRowsRef.recSt_mask, QUBxRowsRef.recSt_mask]
  · show (QPBX.recSt F γ L ω j i T).hist = (QPBX.recSt F γ L ω j i T').hist
    rw [QUBxRowsRef.recSt_hist, QUBxRowsRef.recSt_hist]
  · show (QPBX.recSt F γ L ω j i T).piv = (QPBX.recSt F γ L ω j i T').piv
    rw [QUBxRowsRef.recSt_piv, QUBxRowsRef.recSt_piv]
    rfl
  · exact (keptRows_perm_F3 Y hτ).symm

end Transfer

end QPCodex.CellRule
