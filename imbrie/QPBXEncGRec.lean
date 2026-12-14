import imbrie.QPBXEncG
import imbrie.QPBXEncFInj
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsC
import imbrie.QPBXEncF

/-! # QPBXEncGRec · REC, CODE-INJ, FIBER-LEN, KEPT for the rule-2 code (term side, proved)

Round of 2026-12-08; log `QP_ENCG_log.md`. No existing file is edited.

All of these transfer from the rule-1 proofs, which hold for EVERY guide, through
`QPBXEncG.toTermF2_eq_G` (the rule-2 code is `QPBXEncFRec.toTermG` at the guide
`rstG (usubF τ) τ (gOpt2 …)`):

* `recRowsF2` (REC-F2), from `QPBXEncFRec.recRowsG`;
* `codeInjF2` (CODE-INJ-F2), from `QPBXEncFInj.flF_inj_labelings` (any two guides) and
  `QPBXEncFInj.flF_len`; `fiberLenF2` (FIBER-LEN-F2 at `C_f = 0`);
* `keptF2_of_kept` (KEPT-F2), `rowsF2_of_rows`, `drF2_of_dr` (as `QPBXEncF.keptF_of_kept` …). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPT2Cat QPT2Cover QPT2Code QPBXT
open QPBXTC CLEx QPBXEncF QPBXEncG

namespace QPBXEncGRec

/-! ## 1. The expansion coded by rule 2 -/

section Exp
variable {F : RuleFam} {γ : ℝ}

/-- **The connector-exposing expansion of a rule, coded by the rule-2 encoder.** -/
def toLExpF2 (Y : YRuleC F γ) : LExpC F γ where
  lt := (toLExpC Y).lt
  code := fun L ω j i t τ =>
    toTermF2 (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ)
      (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)

theorem ltsC_F2 (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) : ltsC (toLExpF2 Y) L ω j i t = ltsC (toLExpC Y) L ω j i t :=
  rfl

end Exp

/-! ## 2. REC-F2 -/

/-- **REC-F2 (frozen form)**: as `QPBXEncF.RecRowsFStmt` at `toTermF2`. -/
def RecRowsF2Stmt : Prop :=
  ∀ (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (cut : Note L → Bool) (keep : SInfo L → KRow → Bool)
    (piv : PX.FH.BirthRec → Bool),
    ∀ τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t),
      (QPBX.keptRows F γ L ω j i
          (toTermF2 (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (CD.lo (key F γ ω L j i) + 1)
            piv (toL τ))).Perm
        (keptRowsOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (toL τ))

/-- **REC-F2 (proved).** -/
theorem recRowsF2 : RecRowsF2Stmt := by
  intro F γ L ω j i t cut keep piv τ hτ
  rw [toTermF2_eq_G]
  exact QPBXEncFRec.recRowsG F γ L ω j i t cut keep piv τ hτ _

/-! ## 3. CODE-INJ-F2 and FIBER-LEN-F2 -/

section Code
variable {F : RuleFam} {γ : ℝ}

/-- **CODE-INJ-F2** (frozen form). -/
def CodeInjF2Stmt (Y : YRuleC F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ((toLExpF2 Y).lt L ω j i t).Nodup ∧
        ∀ τ ∈ (toLExpF2 Y).lt L ω j i t, ∀ τ' ∈ (toLExpF2 Y).lt L ω j i t,
          (toLExpF2 Y).code L ω j i t τ = (toLExpF2 Y).code L ω j i t τ' → τ = τ'

/-- Two labelings of one monomial with equal two-pass codes along ANY two guides are equal. -/
theorem inj_any {L : ℕ} (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep keep' : SInfo L → KRow → Bool)
    (pl : PlanC L) (e : CEx L) (τ τ' : CLEx L) (hτ : τ ∈ labelingsC pl e)
    (hτ' : τ' ∈ labelingsC pl e) (U : Finset ℤ) (g g' : Gd) (q : ℤ)
    (h2 : (flF plusAt val keep U g (toL τ) [] q fun _ => false).1 ++
        QPBXLab.revL (flF plusAt val keep U g (toL τ) [] q fun _ => false).2.1 =
      (flF plusAt val keep' U g' (toL τ') [] q fun _ => false).1 ++
        QPBXLab.revL (flF plusAt val keep' U g' (toL τ') [] q fun _ => false).2.1) : τ = τ' := by
  have hl := congrArg List.length h2
  simp only [List.length_append, QPBXLabInj.length_revL] at hl
  have l1 := QPBXEncFInj.flF_len plusAt val keep U g (toL τ) [] q (fun _ => false)
  have l2 := QPBXEncFInj.flF_len plusAt val keep' U g' (toL τ') [] q (fun _ => false)
  have hP : (flF plusAt val keep U g (toL τ) [] q fun _ => false).1.length =
      (flF plusAt val keep' U g' (toL τ') [] q fun _ => false).1.length := by omega
  obtain ⟨hP1, -⟩ := List.append_inj h2 hP
  exact (QPBXEncFInj.flF_inj_labelings plusAt val keep keep' pl U e τ hτ τ' hτ' g g' [] q
    (fun _ => false) hP1).1

/-- **CODE-INJ-F2 (proved, every rule).** -/
theorem codeInjF2 (Y : YRuleC F γ) : CodeInjF2Stmt Y := by
  intro L ω j i t _
  refine ⟨QPBXLabInj.nodup_labelingsC _ _, ?_⟩
  intro τ hτ τ' hτ' h
  have hτ1 : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t) := hτ
  have hτ1' : τ' ∈ labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t) := hτ'
  have h1 := congrArg Term.flow h
  simp only [toLExpF2] at h1
  rw [toTermF2_eq_G, toTermF2_eq_G] at h1
  simp only [QPBXEncFRec.toTermG] at h1
  have h2 := (Flow.node.inj h1).2.2.1
  have hU : usubF (toL τ') = usubF (toL τ) := QPBXEncFInj.usubF_labelingsC _ _ τ' hτ1' τ hτ1
  rw [hU] at h2
  exact inj_any _ _ _ _ _ _ τ τ' hτ1 hτ1' _ _ _ _ h2

/-- **FIBER-LEN-F2** (frozen form). -/
def FiberLenF2Stmt (Y : YRuleC F γ) (Cf : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ T ∈ codesC (toLExpF2 Y) L ω j i t,
        ((((ltsC (toLExpF2 Y) L ω j i t).filter
          fun τ => decide ((toLExpF2 Y).code L ω j i t τ = T)).length : ℕ) : ℝ) ≤
          Real.exp (Cf * grade F γ ω L j i)

/-- **FIBER-LEN-F2 at `C_f = 0` (proved, every rule).** -/
theorem fiberLenF2 (Y : YRuleC F γ) : FiberLenF2Stmt Y 0 := by
  intro L ω j i t hf T _
  obtain ⟨hnd, hinj⟩ := codeInjF2 Y L ω j i t hf
  rw [zero_mul, Real.exp_zero]
  have hle : ((ltsC (toLExpF2 Y) L ω j i t).filter
      fun τ => decide ((toLExpF2 Y).code L ω j i t τ = T)).length ≤ 1 := by
    refine QPBXLab.length_le_one_of_eq _ ((hnd.filter _).filter _) ?_
    intro a ha b hb
    obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
    obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
    have hca : (toLExpF2 Y).code L ω j i t a = T := by simpa using ha2
    have hcb : (toLExpF2 Y).code L ω j i t b = T := by simpa using hb2
    exact hinj a (List.mem_filter.mp ha1).1 b (List.mem_filter.mp hb1).1 (hca.trans hcb.symm)
  exact_mod_cast hle

end Code

/-! ## 4. KEPT-F2, ROWS, DR at the rule-2 code -/

section Transfer
variable {F : RuleFam} {γ : ℝ}

/-- **KEPT-F2** (frozen form). -/
def KeptF2Stmt (Y : YRuleC F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpF2 Y) L ω j i t,
        QPBXY.rowsAll (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ) ≤
          QPBX.keptFac F γ L ω j i ((toLExpF2 Y).code L ω j i t τ) *
            QPBXY.eFac F γ (ersYC Y L ω j i t τ)

theorem keptRows_perm_F2 (Y : YRuleC F γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}
    (hτ : τ ∈ ltsC (toLExpF2 Y) L ω j i t) :
    (QPBX.keptRows F γ L ω j i ((toLExpF2 Y).code L ω j i t τ)).Perm
      (QPBX.keptRows F γ L ω j i ((toLExpC Y).code L ω j i t τ)) := by
  have hτl : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t) :=
    (List.mem_filter.mp hτ).1
  have h1 := recRowsF2 F γ L ω j i t (Y.cut L ω j i t) (fun σ _ => Y.keep L ω j i t τ σ)
    (pivRC Y L ω j i t) τ hτl
  have h2 := hRecRowsCC F γ L ω j i t (Y.cut L ω j i t)
    (fun σ _ => Y.keep L ω j i t τ σ) (pivRC Y L ω j i t) τ hτl
  exact h1.trans h2.symm

/-- **KEPT-F2 from KEPT.** -/
theorem keptF2_of_kept {Y : YRuleC F γ} (hK : KeptStmtC Y) : KeptF2Stmt Y := by
  intro L ω j i t hf τ hτ
  rw [QPBXLab.keptFac_perm (keptRows_perm_F2 Y hτ)]
  exact hK L ω j i t hf τ hτ

/-- **ROWS at the rule-2 code.** -/
theorem rowsF2_of_rows {Y : YRuleC F γ} (h : RowsStmtC Y) : RowsBC (toLExpF2 Y) := by
  intro L ω j i t hf τ hτ r hr
  exact h L ω j i t hf τ hτ r ((keptRows_perm_F2 Y hτ).subset hr)

/-- **DR at the rule-2 code.** -/
theorem drF2_of_dr (hP : QPBXLab.DRPermStmt) {T2 : T2Par} {Y : YRuleC F γ}
    (h : DRStmtC T2 Y) : DRBC T2 (toLExpF2 Y) := by
  intro L ω j i t hf τ hτ
  have h0 := h L ω j i t hf τ hτ
  set T := (toLExpC Y).code L ω j i t τ
  set T' := (toLExpF2 Y).code L ω j i t τ
  refine hP T2 F γ L _ _ (toClass (QPBX.recSt F γ L ω j i T)) (toClass (QPBX.recSt F γ L ω j i T'))
    ?_ ?_ ?_ ?_ h0
  · show (QPBX.recSt F γ L ω j i T).mask = (QPBX.recSt F γ L ω j i T').mask
    rw [QUBxRowsRef.recSt_mask, QUBxRowsRef.recSt_mask]
  · show (QPBX.recSt F γ L ω j i T).hist = (QPBX.recSt F γ L ω j i T').hist
    rw [QUBxRowsRef.recSt_hist, QUBxRowsRef.recSt_hist]
  · show (QPBX.recSt F γ L ω j i T).piv = (QPBX.recSt F γ L ω j i T').piv
    rw [QUBxRowsRef.recSt_piv, QUBxRowsRef.recSt_piv]
    rfl
  · exact (keptRows_perm_F2 Y hτ).symm

end Transfer

end QPBXEncGRec
