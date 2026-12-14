import imbrie.QPFRowRad
import imbrie.QPBXFPerm
import imbrie.QPBXF
import imbrie.QPBXRunOps
import imbrie.QPBXEncFInj
import imbrie.QPBXEncFRec
import imbrie.QPBXTCWeightCoreFin
import imbrie.QPBXEncFBits
import imbrie.QPBXTCWeightLeafRes
import imbrie.QPBXTCWeightEq
import imbrie.QPBXTCWeightLeafPre
import imbrie.QPBXEncFOps
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsC
import imbrie.QPBXEncFAsm
import imbrie.QPBXEncFRun
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTCLinkFin

/-! # QPBXFAsm · the bottom BX assembly at filter level: `bx_open_QF` from the filter form of SEL-CERT

Log: `QP_BXF_log.md`.

`QPBXEncF.bx_open_Q` produces `QPBX.BXTheorem` from SEL-CERT `QPBXTCSel.SelCertStmt` (DR's `KeptRowsDR`
per selected record). The joint-pair route (`QPFRowRad`) proves SEL-CERT only in filter form
(`QPFRowRad.SelCertFStmt`: `QPDR.filt` in place of `KeptRowsDR`). This file re-runs the assembly with the
filter and produces `QPBXF.BXTheoremF`.

**Forked** (each a copy with `KeptRowsDR` ↦ `filt`): `DRBC` ↦ `DRBCF`, `spec_of_piecesC` ↦
`spec_of_piecesCF`, `bx_of_piecesC` ↦ `bx_of_piecesCF`, `bx_of_yruleF` ↦ `bx_of_yruleFF`, `DRStmtC` ↦
`DRStmtCF`, `drF_of_dr` ↦ `drF_of_drF` (with `QPBXFPerm.drPermF` in place of `QPBXLabDR.drPerm`),
`SelOKC` ↦ `SelOKCF`, `PivGoodCx`/`pivYCx`/`keepYCx`/`YRuleYCx` ↦ `…F`, `SelStmtCx` ↦ `SelStmtCxF`,
`selOK_of_selCx`, `rows_dr_of_selCx`, `ers_budgetCx`, `budget_YRuleYCx`, `DRSelStmtCx`, `sel_of_splitCx` ↦
`…F`, `YRuleF3CO` ↦ `YRuleF3COF`, `QUFinO.drSel_of_piecesx`/`drSel_F3O` ↦ `drSel_of_piecesxF`/`drSel_F3OF`,
`bx_F3_Q` ↦ `bx_F3_QF`, `bx_open_Q` ↦ **`bx_open_QF`**.

**The rule changes (not mechanical).** `YRuleF3CO`'s keep/pivot selections are CHOSEN among selections
satisfying `SelOKC`, whose field `dr` is `KeptRowsDR`; the filter-level rule `YRuleF3COF` chooses among
`SelOKCF` selections (field `cert : filt`). The two rules have the SAME cut (`cutYO`), so every statement
that reads the rule only through its cut transfers verbatim (`*_ofCut`: OPS-RUN, PORT-RUN, BITS-RUN-F,
WEIGHT0); STRUCT, KEPT, CODE-INJ-F are proved for every rule. **LAB-RUN-F reads the keep selection**
(`labF … (Y.keep …)`), so `bx_open_QF` takes it at `YRuleF3COF`, not at `YRuleF3CO`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPBXT

namespace QPBXF

open QPBXTC CLEx QPBXEncF QPBXTCStop

/-! ## 1. The pieces at filter level -/

section Pieces
variable {F : RuleFam} {γ : ℝ}

/-- **DR-LINK at filter level**: per surviving term, the Y filter of its record. -/
def DRBCF (T2 : T2Par) (X : LExpC F γ) : Prop :=
  PerTermC X fun L ω j i _ T =>
    filt T2 F γ L (key F γ ω L j i) (grade F γ ω L j i) (toClass (QPBX.recSt F γ L ω j i T))

variable {X : LExpC F γ} {c : QPBX.Consts}

/-- **`SpecF` from the pieces** (`QPBXTC.spec_of_piecesC` with `DRBCF`). -/
theorem spec_of_piecesCF {T2 : T2Par} (hS : SumBC X) (hW : FiberBC X c) (hC : CountBC X c)
    (hR : RowsBC X) (hP : PivBC T2 X) (hD : DRBCF T2 X) (hF : FlowBC X c) (hCE : 0 ≤ c.CE)
    (hV : 0 ≤ c.V) : SpecF T2 (toExpC X hS c) c where
  count := fun L ω j i t hf =>
    le_trans (by exact_mod_cast List.length_filter_le _ _) (hC L ω j i t hf)
  weight := fun L ω j i t hf T hT => by
    rw [termBound_toExpC]
    exact hW L ω j i t hf T (mem_toExpC hT)
  wstop_le := fun _ _ _ _ _ _ _ _ => le_rfl
  erased_sum := fun L ω j i t _ _ _ => by
    have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
    have h1 := QPBXA.ersMax_sum_le c (grade F γ ω L j i)
    have h2 : ((⌊c.CE * grade F γ ω L j i⌋₊ : ℕ) : ℝ) ≤ c.CE * grade F γ ω L j i :=
      Nat.floor_le (mul_nonneg hCE hn)
    exact le_trans (by exact_mod_cast h1) h2
  erased_len := fun L ω j i t _ _ _ => by
    have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
    show ((QPBXA.ersMax c (grade F γ ω L j i)).length : ℝ) ≤ _
    rw [QPBXA.ersMax_length]
    exact Nat.floor_le (mul_nonneg hV hn)
  rows_ok := perTerm_toExpC (hS := hS) hR
  piv_ok := perTerm_toExpC (hS := hS) hP
  kept_filt := perTerm_toExpC (hS := hS) hD
  flow_ops := fun L ω j i t hf T hT => (perTerm_toExpC (hS := hS) hF L ω j i t hf T hT).1
  flow_bits := fun L ω j i t hf T hT => (perTerm_toExpC (hS := hS) hF L ω j i t hf T hT).2.1
  flow_win := fun L ω j i t hf T hT => (perTerm_toExpC (hS := hS) hF L ω j i t hf T hT).2.2

/-- **`BXTheoremF` from the pieces**, over `CLEx`. -/
theorem bx_of_piecesCF {T2 : T2Par} (hS : SumBC X) (hW : FiberBC X c) (hC : CountBC X c)
    (hR : RowsBC X) (hP : PivBC T2 X) (hD : DRBCF T2 X) (hF : FlowBC X c) (hCE : 0 ≤ c.CE)
    (hV : 0 ≤ c.V) : BXTheoremF T2 F γ c :=
  ⟨toExpC X hS c, spec_of_piecesCF hS hW hC hR hP hD hF hCE hV⟩

/-- **`BXTheoremF` at a rule, over the charge-flow code** (`QPBXEncF.bx_of_yruleF` with `DRBCF`). -/
theorem bx_of_yruleFF {T2 : T2Par} (Y : YRuleC F γ) (hW : FiberBC (toLExpF Y) c)
    (hF : FlowBC (toLExpF Y) c) (hR : RowsBC (toLExpF Y)) (hD : DRBCF T2 (toLExpF Y))
    (hn : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → 1 ≤ grade F γ ω L j i)
    (hc0 : 0 ≤ c.cO ∧ 0 ≤ c.cB ∧ 0 ≤ c.cW)
    (hc : (20 * c.cO + 2 * c.cB + 3 * c.cW + 1) * Real.log 2 ≤ c.Cbx)
    (hCE : 0 ≤ c.CE) (hV : 0 ≤ c.V) : BXTheoremF T2 F γ c :=
  bx_of_piecesCF (sumBC_F Y) hW
    (countBC_of_code QPBXM4C.hCodeCount hF (fun L ω j i t => ⟨pivRC Y L ω j i t, fun _ => rfl⟩)
      (fun _ _ _ _ _ _ => wordFlow_toTermF _ _ _ _ _ _) hn hc0 hc)
    hR (pivBC_F T2 Y) hD hF hCE hV

/-- DR-LINK at filter level at a rule over `CLEx` (old code). -/
def DRStmtCF (T2 : T2Par) (Y : YRuleC F γ) : Prop := DRBCF T2 (toLExpC Y)

/-- **DR at the charge-flow code, filter level** (`QPBXEncF.drF_of_dr` with DR-PERM-F). -/
theorem drF_of_drF (hR : RecRowsFStmt) (hP : DRPermFStmt) {T2 : T2Par} {Y : YRuleC F γ}
    (h : DRStmtCF T2 Y) : DRBCF T2 (toLExpF Y) := by
  intro L ω j i t hf τ hτ
  have h0 := h L ω j i t hf τ hτ
  set T := (toLExpC Y).code L ω j i t τ
  set T' := (toLExpF Y).code L ω j i t τ
  refine hP T2 F γ L _ _ (toClass (QPBX.recSt F γ L ω j i T)) (toClass (QPBX.recSt F γ L ω j i T'))
    ?_ ?_ ?_ ?_ h0
  · show (QPBX.recSt F γ L ω j i T).mask = (QPBX.recSt F γ L ω j i T').mask
    rw [QUBxRowsRef.recSt_mask, QUBxRowsRef.recSt_mask]
  · show (QPBX.recSt F γ L ω j i T).hist = (QPBX.recSt F γ L ω j i T').hist
    rw [QUBxRowsRef.recSt_hist, QUBxRowsRef.recSt_hist]
  · show (QPBX.recSt F γ L ω j i T).piv = (QPBX.recSt F γ L ω j i T').piv
    rw [QUBxRowsRef.recSt_piv, QUBxRowsRef.recSt_piv]
    rfl
  · exact (keptRows_perm_F hR Y hτ).symm

end Pieces

/-! ## 2. Statements that read a rule only through its cut -/

section Cut
variable {F : RuleFam} {γ : ℝ} {Y Y' : YRuleC F γ}

theorem ltsC_ofCut (h : Y'.cut = Y.cut) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) :
    ltsC (toLExpC Y') L ω j i t = ltsC (toLExpC Y) L ω j i t := by
  simp only [ltsC, toLExpC, h]

theorem opsRun_ofCut (h : Y'.cut = Y.cut) {Ko : ℝ} (hO : OpsRunStmtC Y Ko) : OpsRunStmtC Y' Ko := by
  intro L ω j i t hf τ hτ
  rw [ltsC_ofCut h] at hτ
  exact hO L ω j i t hf τ hτ

theorem portRun_ofCut (h : Y'.cut = Y.cut) {Kp : ℝ} (hP : PortRunStmt Y Kp) : PortRunStmt Y' Kp := by
  intro L ω j i t hf τ hτ
  rw [ltsC_F, ltsC_ofCut h] at hτ
  exact hP L ω j i t hf τ hτ

theorem bitsRunF_ofCut (h : Y'.cut = Y.cut) {Kf : ℝ} (hB : BitsRunFStmt Y Kf) :
    BitsRunFStmt Y' Kf := by
  intro L ω j i t hf τ hτ
  rw [ltsC_F, ltsC_ofCut h] at hτ
  exact hB L ω j i t hf τ hτ

theorem weight0_ofCut (h : Y'.cut = Y.cut) {K Cw ρw : ℝ} (hW : QPBXTCWeight.WeightStmtC0 Y K Cw ρw) :
    QPBXTCWeight.WeightStmtC0 Y' K Cw ρw := by
  intro L ω j i t hf τ hτ
  rw [ltsC_ofCut h] at hτ
  exact hW L ω j i t hf τ hτ

end Cut

/-! ## 3. Y's rule at filter level -/

section Sel
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (T2 : T2Par) (c : QPBX.Consts)

/-- **An admissible selection for one term, filter level** (`QPBXTC.SelOKC` with `filt` in place of
`KeptRowsDR`). -/
structure SelOKCF (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (pv : PX.FH.BirthRec → Bool) (τ : CLEx L) (keep : SInfo L → Bool) : Prop where
  sum_le : (((ersOfC F γ L ω keep τ).sum : ℕ) : ℝ) ≤ c.CE * grade F γ ω L j i
  len_le : ((ersOfC F γ L ω keep τ).length : ℝ) ≤ c.V * grade F γ ω L j i
  rows : ∀ r ∈ QPBX.keptRows F γ L ω j i (codeOfC F γ L ω j i pv keep τ),
    QPRLT2.RowOK F γ L ω j i r
  cert : filt T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
    (toClass (QPBX.recSt F γ L ω j i (codeOfC F γ L ω j i pv keep τ)))

def PivGoodCxF (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (pv : PX.FH.BirthRec → Bool) : Prop :=
  CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
    ∃ keep, SelOKCF F γ T2 c L ω j i pv τ keep

/-- Pivot selection at filter level (fallback: every birth). -/
def pivYCxF (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) : PX.FH.BirthRec → Bool :=
  if h : ∃ pv, PivGoodCxF F γ cut T2 c L ω j i t pv then Classical.choose h else fun _ => true

/-- Kept/erased status at filter level (fallback: keep every row). -/
def keepYCxF (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) : SInfo L → Bool :=
  if h : ∃ keep, SelOKCF F γ T2 c L ω j i (pivYCxF F γ cut T2 c L ω j i t) τ keep then
    Classical.choose h
  else fun _ => true

/-- **Y's rule at the cut `cut`, filter level** (`QPBXTCStop.YRuleYCx` choosing among `SelOKCF`). -/
def YRuleYCxF : YRuleC F γ where
  cut := cut
  keep := keepYCxF F γ cut T2 c
  piv := pivYCxF F γ cut T2 c

theorem yRuleYCxF_cut : (YRuleYCxF F γ cut T2 c).cut = (YRuleYCx F γ cut T2 c).cut := rfl

def SelStmtCxF : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), ∃ pv, PivGoodCxF F γ cut T2 c L ω j i t pv

theorem selOK_of_selCxF (h : SelStmtCxF F γ cut T2 c) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpC (YRuleYCxF F γ cut T2 c)) L ω j i t) :
    SelOKCF F γ T2 c L ω j i (pivYCxF F γ cut T2 c L ω j i t) τ
      (keepYCxF F γ cut T2 c L ω j i t τ) := by
  have hm := List.mem_filter.mp hτ
  have hne : lEvalC τ ≠ 0 := by simpa using hm.2
  have hex : ∃ pv, PivGoodCxF F γ cut T2 c L ω j i t pv := h L ω j i t
  have hp : PivGoodCxF F γ cut T2 c L ω j i t (pivYCxF F γ cut T2 c L ω j i t) := by
    unfold pivYCxF
    split_ifs
    exact Classical.choose_spec hex
  have hk : ∃ keep, SelOKCF F γ T2 c L ω j i (pivYCxF F γ cut T2 c L ω j i t) τ keep :=
    hp hf τ hm.1 hne
  unfold keepYCxF
  split_ifs
  exact Classical.choose_spec hk

/-- **ROWS and DR (filter level) at the rule from `SelStmtCxF`.** -/
theorem rows_dr_of_selCxF (h : SelStmtCxF F γ cut T2 c) :
    RowsStmtC (YRuleYCxF F γ cut T2 c) ∧ DRStmtCF T2 (YRuleYCxF F γ cut T2 c) :=
  ⟨fun _ _ _ _ _ hf _ hτ => (selOK_of_selCxF F γ cut T2 c h hf hτ).rows,
    fun _ _ _ _ _ hf _ hτ => (selOK_of_selCxF F γ cut T2 c h hf hτ).cert⟩

theorem ers_budgetCxF (hCE : 0 ≤ c.CE) (hV : 0 ≤ c.V) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) :
    (((ersOfC F γ L ω (keepYCxF F γ cut T2 c L ω j i t τ) τ).sum : ℕ) : ℝ) ≤
        c.CE * grade F γ ω L j i ∧
      ((ersOfC F γ L ω (keepYCxF F γ cut T2 c L ω j i t τ) τ).length : ℝ) ≤
        c.V * grade F γ ω L j i := by
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  unfold keepYCxF
  split_ifs with hk
  · exact ⟨(Classical.choose_spec hk).sum_le, (Classical.choose_spec hk).len_le⟩
  · show (((QPBXY.ersOf F γ L ω (fun _ => true) (toL τ)).sum : ℕ) : ℝ) ≤ _ ∧
      ((QPBXY.ersOf F γ L ω (fun _ => true) (toL τ)).length : ℝ) ≤ _
    rw [QPBXY.ersOf_true]
    simp only [List.sum_nil, Nat.cast_zero, List.length_nil]
    exact ⟨mul_nonneg hCE hn, mul_nonneg hV hn⟩

theorem budget_YRuleYCxF (hCE : 0 ≤ c.CE) (hV : 0 ≤ c.V) :
    BudgetStmtC (YRuleYCxF F γ cut T2 c) c :=
  fun L ω j i t τ => ers_budgetCxF F γ cut T2 c hCE hV L ω j i t τ

/-- **DR-SEL at filter level** at the cut `cut` (`QPBXTCStop.DRSelStmtCx` with `filt`). -/
def DRSelStmtCxF : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), ∃ pv : PX.FH.BirthRec → Bool,
      CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ keep : SInfo L → Bool,
          (((ersOfC F γ L ω keep τ).sum : ℕ) : ℝ) ≤ c.CE * grade F γ ω L j i ∧
          ((ersOfC F γ L ω keep τ).length : ℝ) ≤ c.V * grade F γ ω L j i ∧
          filt T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
            (toClass (QPBX.recSt F γ L ω j i (codeOfC F γ L ω j i pv keep τ)))

theorem sel_of_splitCxF (hA : RowsAllStmtCx F γ cut) (hD : DRSelStmtCxF F γ cut T2 c) :
    SelStmtCxF F γ cut T2 c := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := hD L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, h1, h2, h3⟩ := hpv hf τ hτ hne
  exact ⟨keep, ⟨h1, h2, rowOK_of_allCx F γ cut hA hf hτ pv keep, h3⟩⟩

/-- `DRSelStmtCx` gives `DRSelStmtCxF` (`V ≥ 0`). -/
theorem drSelF_of_drSel (hV : 0 ≤ T2.K.V) (h : DRSelStmtCx F γ cut T2 c) :
    DRSelStmtCxF F γ cut T2 c := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := h L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, h1, h2, h3⟩ := hpv hf τ hτ hne
  exact ⟨keep, h1, h2, QPDR.filt_of_kept hV h3⟩

end Sel

/-! ## 4. At `F3`: the rule, DR-SEL from the filter form of SEL-CERT -/

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}
open QPBXTCLink

/-- **Y's rule at `F3` with the occurrence-matched cut, filter level**: `QPBXTCLink.YRuleF3CO` with
selections chosen among `SelOKCF` (same cut `cutYO`). -/
def YRuleF3COF (γ : ℝ) : YRuleC (QXFinal3.F3 P q) γ :=
  YRuleYCxF (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3)) (QXFinal3.T3 P q)
    (QXFinal3.cBX q)

theorem yRuleF3COF_cut (γ : ℝ) :
    (YRuleF3COF (P := P) (q := q) γ).cut = (YRuleF3CO (P := P) (q := q) γ).cut := rfl

/-- **KEPT at `YRuleF3COF`** (`QPBXTCKept.kept`, every rule). -/
theorem kept_F3OF {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) :
    KeptStmtC (YRuleF3COF (P := P) (q := q) γ) :=
  QPBXTCKept.kept (fun ω L t g => QUWt.window_F3 hγ ω L t g) (QXFinal.eps_X hγ).1
    (QPConstEx.τT_pos _) _

/-- **DR-SEL (filter level) at any cut family from TREE-LINK and the filter form of SEL-CERT**
(`QUFinO.drSel_of_piecesx`, same proof). -/
theorem drSel_of_piecesxF {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ)
    {cut : CutFam (QXFinal3.F3 P q) γ}
    (hTL : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
      (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx), CapFail (QXFinal3.F3 P q) γ L ω j i t →
        TL (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i) (cut L ω j i t)
          (QPBXY.StopAt (QXFinal3.F3 P q) γ (2 / 3) L ω j i) [] ((texCAt (QXFinal3.F3 P q) γ ω L j).ord i))
    (hS : QPFRowRad.SelCertFStmt (QXFinal3.F3 P q) γ cut (QXFinal3.T3 P q) QPBXY.kT) :
    DRSelStmtCxF (QXFinal3.F3 P q) γ cut (QXFinal3.T3 P q) (QXFinal3.cBX q) := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := hS L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, ⟨Y⟩, hdr⟩ := hpv hf τ hτ hne
  obtain ⟨h1, h2⟩ := QUFinO.budget_of_ycertx hγ hf (hTL L ω j i t hf) hτ keep Y
  exact ⟨keep, h1, h2, hdr⟩

/-- **DR-SEL (filter level) at `cutYO`** from `SpineStmt`, `CoincStmt` and the filter form of SEL-CERT. -/
theorem drSel_F3OF {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ)
    (hSp : SpineStmt (QXFinal3.F3 P q) γ) (hC : CoincStmt (QXFinal3.F3 P q) γ (2 / 3))
    (hS : QPFRowRad.SelCertFStmt (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3))
      (QXFinal3.T3 P q) QPBXY.kT) :
    DRSelStmtCxF (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3)) (QXFinal3.T3 P q)
      (QXFinal3.cBX q) :=
  drSel_of_piecesxF hγ (treeLink_F3O_of γ hγ hSp hC) hS

/-- **`BXTheoremF` at `YRuleF3COF` for a general `q`** (`QPBXEncF.bx_F3_Q` at filter level). -/
theorem bx_F3_QF {Ko Kp Kf Kw : ℝ}
    (hW : ∀ γ, (QXFinal3.F3 P q).InRange γ → ∃ K Cw ρw : ℝ, 0 ≤ K ∧
      Cw ≤ QPConstEx.CT2 / 2 ∧ ρw ≤ QPConstEx.ρT2 ∧ StructStmtC (YRuleF3COF (P := P) (q := q) γ) K ∧
      QPBXTCWeight.WeightStmtC0 (YRuleF3COF (P := P) (q := q) γ) K Cw ρw ∧
      CodeInjFStmt (YRuleF3COF (P := P) (q := q) γ))
    (hRec : RecRowsFStmt) (hPerm : DRPermFStmt) (hO : OpsCFStmt) (hB : BitsCFStmt)
    (hRun : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      OpsRunStmtC (YRuleF3COF (P := P) (q := q) γ) Ko ∧
        PortRunStmt (YRuleF3COF (P := P) (q := q) γ) Kp ∧
        BitsRunFStmt (YRuleF3COF (P := P) (q := q) γ) Kf ∧
        LabRunStmtF (YRuleF3COF (P := P) (q := q) γ) Kw)
    (hD : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      DRSelStmtCxF (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3)) (QXFinal3.T3 P q)
        (QXFinal3.cBX q))
    (hc0 : 0 ≤ q.cO ∧ 0 ≤ q.cB ∧ 0 ≤ q.cW)
    (hc : (20 * q.cO + 2 * q.cB + 3 * q.cW + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2)
    (hKo : 3 * Ko + 8 * Kp ≤ q.cO) (hKb : 2 * Kf + Ko ≤ q.cB) (hKw : 2 * Kw ≤ q.cW) :
    ∀ γ, (QXFinal3.F3 P q).InRange γ →
      BXTheoremF (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q) := by
  intro γ hγ
  obtain ⟨K, Cw, ρw, hK0, hCw, hρ, hS, hWt, hFS⟩ := hW γ hγ
  obtain ⟨hOR, hPR, hBR, hLR⟩ := hRun γ hγ
  have hε := QXFinal.eps_X hγ
  have hfib : FiberBC (toLExpF (YRuleF3COF (P := P) (q := q) γ)) (QXFinal3.cBX q) :=
    fiber_of_splitF0 hK0 hS (keptF_of_kept hRec (kept_F3OF hγ)) hWt (fiberLenF_of_inj hFS)
      (budget_YRuleYCxF _ _ _ _ _ (by show (0 : ℝ) ≤ QPConstEx.CET2; norm_num [QPConstEx.CET2])
        (by show (0 : ℝ) ≤ QPConstEx.VT2; norm_num [QPConstEx.VT2])) (by rw [add_zero]; exact hCw)
      hρ hε.1 hε.2
      (QPConstEx.τT_pos _) (QPConstEx.τT_le_one _) QPConstEx.κT_pos.le
  have hflow : FlowBC (toLExpF (YRuleF3COF (P := P) (q := q) γ)) (QXFinal3.cBX q) :=
    flowStmt_of_partsF hO hB hOR hPR hBR hLR hKo hKb hKw
  have hsel := rows_dr_of_selCxF _ _ _ _ _ (sel_of_splitCxF _ _ _ _ _ (rowsAll_F3O γ hγ) (hD γ hγ))
  refine bx_of_yruleFF (YRuleF3COF (P := P) (q := q) γ) hfib hflow (rowsF_of_rows hRec hsel.1)
    (drF_of_drF hRec hPerm hsel.2) (QPBXW3.grade_one_F3 hγ) hc0 hc ?_ ?_
  · show (0 : ℝ) ≤ QPConstEx.CET2
    norm_num [QPConstEx.CET2]
  · show (0 : ℝ) ≤ QPConstEx.VT2
    norm_num [QPConstEx.VT2]

/-- **`BXTheoremF` for a general `q`, every proved hypothesis discharged** (`QPBXEncF.bx_open_Q` with
SEL-CERT in filter form). Remaining: PORT-RUN at `Kp`, BITS-RUN-F at `Kf` (both at `YRuleF3CO`, as in
`bx_open_Q`: they read the rule only through its cut), LAB-RUN-F at `Kw` **at the filter-level rule
`YRuleF3COF`** (it reads the keep selection), SEL-CERT in filter form (`QPFRowRad.SelCertFStmt`); and the
conditions on `q`'s count constants. -/
theorem bx_open_QF {Ko Kp Kf Kw : ℝ} (hKo151 : 151 ≤ Ko)
    (hc0 : 0 ≤ q.cO ∧ 0 ≤ q.cB ∧ 0 ≤ q.cW)
    (hc : (20 * q.cO + 2 * q.cB + 3 * q.cW + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2)
    (hKo : 3 * Ko + 8 * Kp ≤ q.cO) (hKb : 2 * Kf + Ko ≤ q.cB) (hKw : 2 * Kw ≤ q.cW)
    (hPR : ∀ γ, (QXFinal3.F3 P q).InRange γ → PortRunStmt (YRuleF3CO (P := P) (q := q) γ) Kp)
    (hBR : ∀ γ, (QXFinal3.F3 P q).InRange γ → BitsRunFStmt (YRuleF3CO (P := P) (q := q) γ) Kf)
    (hLR : ∀ γ, (QXFinal3.F3 P q).InRange γ → LabRunStmtF (YRuleF3COF (P := P) (q := q) γ) Kw)
    (hSF : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      QPFRowRad.SelCertFStmt (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3))
        (QXFinal3.T3 P q) QPBXY.kT) :
    ∀ γ, (QXFinal3.F3 P q).InRange γ →
      BXTheoremF (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q) :=
  bx_F3_QF (P := P) (q := q) (Ko := Ko) (Kp := Kp) (Kf := Kf) (Kw := Kw)
    (fun γ hγ => ⟨QPBXTCStruct.Kst, _, _, QPBXTCStruct.Kst_nonneg,
      (QPBXTCWeightCore.cw_le_16.trans (by norm_num [QPConstEx.CT2])),
      QPBXY.rho_row,
      QPBXTCStruct.struct_rule P q γ hγ _,
      weight0_ofCut (yRuleF3COF_cut γ)
        (QPBXTCWeightCore.weight0_F3O γ hγ (QPBXTCCresFin.spine_F3 hγ)
          (QPBXTCCresFin.coinc_F3 hγ _) QPBXTCWeightEq.wNEq
          (QPBXTCWeightLeaf.resOneCell_F3 hγ) (QPBXTCWeightLeaf.prefixSharp_F3 hγ)),
      QPBXEncFInj.codeInjF _⟩)
    QPBXEncFRec.recRowsF drPermF QPBXEncFOps.opsCF QPBXEncFBits.bitsCF
    (fun γ hγ => ⟨opsRun_ofCut (yRuleF3COF_cut γ)
        (QPBXRun.opsRun_F3O_K γ hγ (QPBXTCCresFin.spine_F3 hγ) (QPBXTCCresFin.coinc_F3 hγ _) hKo151),
      portRun_ofCut (yRuleF3COF_cut γ) (hPR γ hγ), bitsRunF_ofCut (yRuleF3COF_cut γ) (hBR γ hγ),
      hLR γ hγ⟩)
    (fun γ hγ => drSel_F3OF hγ (QPBXTCCresFin.spine_F3 hγ) (QPBXTCCresFin.coinc_F3 hγ _) (hSF γ hγ))
    hc0 hc hKo hKb hKw

/-- Sanity: SEL-CERT in typed form gives the hypothesis `hSF` (`QPFRowRad.selCertF_of_selCert`), so
`bx_open_QF`'s SEL-CERT input is no stronger than `bx_open_Q`'s. -/
theorem selCertF_of_selCert_F3 (γ : ℝ)
    (hS : QPBXTCSel.SelCertStmt (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3))
      (QXFinal3.T3 P q) QPBXY.kT) :
    QPFRowRad.SelCertFStmt (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3))
      (QXFinal3.T3 P q) QPBXY.kT :=
  QPFRowRad.selCertF_of_selCert (QPConstEx.K2_legal P.densityBound).V_nonneg hS

end F3

end QPBXF
