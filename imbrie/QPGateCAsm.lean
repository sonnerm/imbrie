import imbrie.QPGateCSel
import imbrie.QPBXFAsm
import imbrie.QPGateCBX
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsC
import imbrie.QPBXEncFAsm
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCLinkF3

/-! # QPGateCAsm · route (C): the bottom BX assembly on `D_c^{gap}` (`bx_open_QG`) and the top

Round of 2026-12-08. Log: `QP_GATEC_log.md`. New file; no existing file edited.

A copy of `QPBXFAsm` with the Y filter `filt` replaced by `filtG` (the filter on `D_c^{gap}`):

* §1 pieces: `DRBCG`, `spec_of_piecesCG`, `bx_of_piecesCG`, `bx_of_yruleFG`, `DRStmtCG`, `toCertG_perm`,
  **`drPermG`** (DR-PERM on `D_c^{gap}`, proved), `drF_of_drG`.
* §2 Y's rule choosing among `SelOKCG` selections: `YRuleYCxG` (same cut as `YRuleYCx`, `yRuleYCxG_cut`),
  `selOK_of_selCxG`, `rows_dr_of_selCxG`, `budget_YRuleYCxG`, `DRSelStmtCxG`, `sel_of_splitCxG`.
* §3 at `F3`: `YRuleF3COG` (same cut `cutYO`), `kept_F3OG`, `drSel_F3OG`, `bx_F3_QG`, **`bx_open_QG`**
  (`bx_open_QF` with SEL-CERT on `D_c^{gap}`; LAB-RUN-F at `YRuleF3COG`).
* §4 the route-(C) SEL-CERT at `F3 P qStar` with `cg = 1` admissible, and the top. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPBXT

namespace QPGateC

open QPBXTC CLEx QPBXEncF QPBXTCStop QPBXF

/-! ## 1. The pieces on `D_c^{gap}` -/

section Pieces
variable {F : RuleFam} {γ : ℝ}

/-- **DR-LINK on `D_c^{gap}`**: per surviving term, the Y filter on `D_c^{gap}` of its record. -/
def DRBCG (T2 : T2Par) (X : LExpC F γ) : Prop :=
  PerTermC X fun L ω j i _ T =>
    filtG T2 F γ L (key F γ ω L j i) (grade F γ ω L j i) (toClass (QPBX.recSt F γ L ω j i T))

variable {X : LExpC F γ} {c : QPBX.Consts}

theorem spec_of_piecesCG {T2 : T2Par} (hS : SumBC X) (hW : FiberBC X c) (hC : CountBC X c)
    (hR : RowsBC X) (hP : PivBC T2 X) (hD : DRBCG T2 X) (hF : FlowBC X c) (hCE : 0 ≤ c.CE)
    (hV : 0 ≤ c.V) : SpecG T2 (toExpC X hS c) c where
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
  kept_filtG := perTerm_toExpC (hS := hS) hD
  flow_ops := fun L ω j i t hf T hT => (perTerm_toExpC (hS := hS) hF L ω j i t hf T hT).1
  flow_bits := fun L ω j i t hf T hT => (perTerm_toExpC (hS := hS) hF L ω j i t hf T hT).2.1
  flow_win := fun L ω j i t hf T hT => (perTerm_toExpC (hS := hS) hF L ω j i t hf T hT).2.2

theorem bx_of_piecesCG {T2 : T2Par} (hS : SumBC X) (hW : FiberBC X c) (hC : CountBC X c)
    (hR : RowsBC X) (hP : PivBC T2 X) (hD : DRBCG T2 X) (hF : FlowBC X c) (hCE : 0 ≤ c.CE)
    (hV : 0 ≤ c.V) : BXTheoremG T2 F γ c :=
  ⟨toExpC X hS c, spec_of_piecesCG hS hW hC hR hP hD hF hCE hV⟩

theorem bx_of_yruleFG {T2 : T2Par} (Y : YRuleC F γ) (hW : FiberBC (toLExpF Y) c)
    (hF : FlowBC (toLExpF Y) c) (hR : RowsBC (toLExpF Y)) (hD : DRBCG T2 (toLExpF Y))
    (hn : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → 1 ≤ grade F γ ω L j i)
    (hc0 : 0 ≤ c.cO ∧ 0 ≤ c.cB ∧ 0 ≤ c.cW)
    (hc : (20 * c.cO + 2 * c.cB + 3 * c.cW + 1) * Real.log 2 ≤ c.Cbx)
    (hCE : 0 ≤ c.CE) (hV : 0 ≤ c.V) : BXTheoremG T2 F γ c :=
  bx_of_piecesCG (sumBC_F Y) hW
    (countBC_of_code QPBXM4C.hCodeCount hF (fun L ω j i t => ⟨pivRC Y L ω j i t, fun _ => rfl⟩)
      (fun _ _ _ _ _ _ => wordFlow_toTermF _ _ _ _ _ _) hn hc0 hc)
    hR (pivBC_F T2 Y) hD hF hCE hV

def DRStmtCG (T2 : T2Par) (Y : YRuleC F γ) : Prop := DRBCG T2 (toLExpC Y)

/-- The class on `D_c^{gap}` of a permuted record is the re-indexed class (`QPBXLabDR.toCert_perm`). -/
theorem toCertG_perm (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (S Q : Finset ℤ) (c c' : T2Class)
    (n : ℕ) (d : CertData S c.rows.length) (hm : c.mask = c'.mask) (hh : c.hist = c'.hist)
    (hp : c.piv = c'.piv) (σ : Fin c'.rows.length ≃ Fin c.rows.length)
    (hσ : ∀ i, c'.rows.get i = c.rows.get (σ i)) :
    toCertG T F γ L S Q c' n (QPBXLabDR.reData σ d) =
      QPBXLabDR.reindex (toCertG T F γ L S Q c n d) σ := by
  obtain ⟨m, h, r, p⟩ := c
  obtain ⟨m', h', r', p'⟩ := c'
  simp only at hm hh hp
  subst hm hh hp
  simp only at hσ
  unfold toCertG CertClass.withDom toCert QPBXLabDR.reindex
  congr 1
  funext i x
  simp only [hσ]
  rfl

/-- **DR-PERM on `D_c^{gap}`** (proved, as `QPBXFPerm.drPermF`). -/
theorem drPermG (T2 : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c c' : T2Class)
    (hm : c.mask = c'.mask) (hh : c.hist = c'.hist) (hp : c.piv = c'.piv) (hperm : c.rows.Perm c'.rows)
    (hf : filtG T2 F γ L e n c) : filtG T2 F γ L e n c' := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨σ, hσ⟩ := QPBXLabDR.exists_equiv_of_perm hperm.symm
  have hT := toCertG_perm T2 F γ L (QuC e) (Qu e) c c' n d hm hh hp σ hσ
  refine ⟨QPBXLabDR.reData σ d, ?_⟩
  rw [hT]
  exact cert_reindex (c := toCertG T2 F γ L (QuC e) (Qu e) c n d) σ hd

theorem drF_of_drG (hR : RecRowsFStmt) {T2 : T2Par} {Y : YRuleC F γ}
    (h : DRStmtCG T2 Y) : DRBCG T2 (toLExpF Y) := by
  intro L ω j i t hf τ hτ
  have h0 := h L ω j i t hf τ hτ
  set T := (toLExpC Y).code L ω j i t τ
  set T' := (toLExpF Y).code L ω j i t τ
  refine drPermG T2 F γ L _ _ (toClass (QPBX.recSt F γ L ω j i T)) (toClass (QPBX.recSt F γ L ω j i T'))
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

/-! ## 2. Y's rule on `D_c^{gap}` -/

section Sel
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (T2 : T2Par) (c : QPBX.Consts)

structure SelOKCG (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (pv : PX.FH.BirthRec → Bool) (τ : CLEx L) (keep : SInfo L → Bool) : Prop where
  sum_le : (((ersOfC F γ L ω keep τ).sum : ℕ) : ℝ) ≤ c.CE * grade F γ ω L j i
  len_le : ((ersOfC F γ L ω keep τ).length : ℝ) ≤ c.V * grade F γ ω L j i
  rows : ∀ r ∈ QPBX.keptRows F γ L ω j i (codeOfC F γ L ω j i pv keep τ),
    QPRLT2.RowOK F γ L ω j i r
  cert : filtG T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
    (toClass (QPBX.recSt F γ L ω j i (codeOfC F γ L ω j i pv keep τ)))

def PivGoodCxG (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (pv : PX.FH.BirthRec → Bool) : Prop :=
  CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
    ∃ keep, SelOKCG F γ T2 c L ω j i pv τ keep

def pivYCxG (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) : PX.FH.BirthRec → Bool :=
  if h : ∃ pv, PivGoodCxG F γ cut T2 c L ω j i t pv then Classical.choose h else fun _ => true

def keepYCxG (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) : SInfo L → Bool :=
  if h : ∃ keep, SelOKCG F γ T2 c L ω j i (pivYCxG F γ cut T2 c L ω j i t) τ keep then
    Classical.choose h
  else fun _ => true

/-- **Y's rule at the cut `cut` on `D_c^{gap}`** (chooses among `SelOKCG` selections). -/
def YRuleYCxG : YRuleC F γ where
  cut := cut
  keep := keepYCxG F γ cut T2 c
  piv := pivYCxG F γ cut T2 c

theorem yRuleYCxG_cut : (YRuleYCxG F γ cut T2 c).cut = (YRuleYCx F γ cut T2 c).cut := rfl

def SelStmtCxG : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), ∃ pv, PivGoodCxG F γ cut T2 c L ω j i t pv

theorem selOK_of_selCxG (h : SelStmtCxG F γ cut T2 c) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpC (YRuleYCxG F γ cut T2 c)) L ω j i t) :
    SelOKCG F γ T2 c L ω j i (pivYCxG F γ cut T2 c L ω j i t) τ
      (keepYCxG F γ cut T2 c L ω j i t τ) := by
  have hm := List.mem_filter.mp hτ
  have hne : lEvalC τ ≠ 0 := by simpa using hm.2
  have hex : ∃ pv, PivGoodCxG F γ cut T2 c L ω j i t pv := h L ω j i t
  have hp : PivGoodCxG F γ cut T2 c L ω j i t (pivYCxG F γ cut T2 c L ω j i t) := by
    unfold pivYCxG
    split_ifs
    exact Classical.choose_spec hex
  have hk : ∃ keep, SelOKCG F γ T2 c L ω j i (pivYCxG F γ cut T2 c L ω j i t) τ keep :=
    hp hf τ hm.1 hne
  unfold keepYCxG
  split_ifs
  exact Classical.choose_spec hk

theorem rows_dr_of_selCxG (h : SelStmtCxG F γ cut T2 c) :
    RowsStmtC (YRuleYCxG F γ cut T2 c) ∧ DRStmtCG T2 (YRuleYCxG F γ cut T2 c) :=
  ⟨fun _ _ _ _ _ hf _ hτ => (selOK_of_selCxG F γ cut T2 c h hf hτ).rows,
    fun _ _ _ _ _ hf _ hτ => (selOK_of_selCxG F γ cut T2 c h hf hτ).cert⟩

theorem ers_budgetCxG (hCE : 0 ≤ c.CE) (hV : 0 ≤ c.V) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) :
    (((ersOfC F γ L ω (keepYCxG F γ cut T2 c L ω j i t τ) τ).sum : ℕ) : ℝ) ≤
        c.CE * grade F γ ω L j i ∧
      ((ersOfC F γ L ω (keepYCxG F γ cut T2 c L ω j i t τ) τ).length : ℝ) ≤
        c.V * grade F γ ω L j i := by
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  unfold keepYCxG
  split_ifs with hk
  · exact ⟨(Classical.choose_spec hk).sum_le, (Classical.choose_spec hk).len_le⟩
  · show (((QPBXY.ersOf F γ L ω (fun _ => true) (toL τ)).sum : ℕ) : ℝ) ≤ _ ∧
      ((QPBXY.ersOf F γ L ω (fun _ => true) (toL τ)).length : ℝ) ≤ _
    rw [QPBXY.ersOf_true]
    simp only [List.sum_nil, Nat.cast_zero, List.length_nil]
    exact ⟨mul_nonneg hCE hn, mul_nonneg hV hn⟩

theorem budget_YRuleYCxG (hCE : 0 ≤ c.CE) (hV : 0 ≤ c.V) :
    BudgetStmtC (YRuleYCxG F γ cut T2 c) c :=
  fun L ω j i t τ => ers_budgetCxG F γ cut T2 c hCE hV L ω j i t τ

def DRSelStmtCxG : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), ∃ pv : PX.FH.BirthRec → Bool,
      CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ keep : SInfo L → Bool,
          (((ersOfC F γ L ω keep τ).sum : ℕ) : ℝ) ≤ c.CE * grade F γ ω L j i ∧
          ((ersOfC F γ L ω keep τ).length : ℝ) ≤ c.V * grade F γ ω L j i ∧
          filtG T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
            (toClass (QPBX.recSt F γ L ω j i (codeOfC F γ L ω j i pv keep τ)))

theorem sel_of_splitCxG (hA : RowsAllStmtCx F γ cut) (hD : DRSelStmtCxG F γ cut T2 c) :
    SelStmtCxG F γ cut T2 c := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := hD L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, h1, h2, h3⟩ := hpv hf τ hτ hne
  exact ⟨keep, ⟨h1, h2, rowOK_of_allCx F γ cut hA hf hτ pv keep, h3⟩⟩

end Sel

/-! ## 3. At `F3` -/

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}
open QPBXTCLink

/-- **Y's rule at `F3` on `D_c^{gap}`** (same cut `cutYO` as `YRuleF3CO`, `YRuleF3COF`). -/
def YRuleF3COG (γ : ℝ) : YRuleC (QXFinal3.F3 P q) γ :=
  YRuleYCxG (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3)) (QXFinal3.T3 P q)
    (QXFinal3.cBX q)

theorem yRuleF3COG_cut (γ : ℝ) :
    (YRuleF3COG (P := P) (q := q) γ).cut = (YRuleF3CO (P := P) (q := q) γ).cut := rfl

theorem kept_F3OG {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) :
    KeptStmtC (YRuleF3COG (P := P) (q := q) γ) :=
  QPBXTCKept.kept (fun ω L t g => QUWt.window_F3 hγ ω L t g) (QXFinal.eps_X hγ).1
    (QPConstEx.τT_pos _) _

theorem drSel_of_piecesxG {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ)
    {cut : CutFam (QXFinal3.F3 P q) γ}
    (hTL : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
      (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx), CapFail (QXFinal3.F3 P q) γ L ω j i t →
        TL (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i) (cut L ω j i t)
          (QPBXY.StopAt (QXFinal3.F3 P q) γ (2 / 3) L ω j i) [] ((texCAt (QXFinal3.F3 P q) γ ω L j).ord i))
    (hS : SelCertGStmt (QXFinal3.F3 P q) γ cut (QXFinal3.T3 P q) QPBXY.kT) :
    DRSelStmtCxG (QXFinal3.F3 P q) γ cut (QXFinal3.T3 P q) (QXFinal3.cBX q) := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := hS L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, ⟨Y⟩, hdr⟩ := hpv hf τ hτ hne
  obtain ⟨h1, h2⟩ := QUFinO.budget_of_ycertx hγ hf (hTL L ω j i t hf) hτ keep Y
  exact ⟨keep, h1, h2, hdr⟩

theorem drSel_F3OG {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ)
    (hSp : SpineStmt (QXFinal3.F3 P q) γ) (hC : CoincStmt (QXFinal3.F3 P q) γ (2 / 3))
    (hS : SelCertGStmt (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3))
      (QXFinal3.T3 P q) QPBXY.kT) :
    DRSelStmtCxG (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3)) (QXFinal3.T3 P q)
      (QXFinal3.cBX q) :=
  drSel_of_piecesxG hγ (treeLink_F3O_of γ hγ hSp hC) hS

theorem bx_F3_QG {Ko Kp Kf Kw : ℝ}
    (hW : ∀ γ, (QXFinal3.F3 P q).InRange γ → ∃ K Cw ρw : ℝ, 0 ≤ K ∧
      Cw ≤ QPConstEx.CT2 / 2 ∧ ρw ≤ QPConstEx.ρT2 ∧ StructStmtC (YRuleF3COG (P := P) (q := q) γ) K ∧
      QPBXTCWeight.WeightStmtC0 (YRuleF3COG (P := P) (q := q) γ) K Cw ρw ∧
      CodeInjFStmt (YRuleF3COG (P := P) (q := q) γ))
    (hRec : RecRowsFStmt) (hO : OpsCFStmt) (hB : BitsCFStmt)
    (hRun : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      OpsRunStmtC (YRuleF3COG (P := P) (q := q) γ) Ko ∧
        PortRunStmt (YRuleF3COG (P := P) (q := q) γ) Kp ∧
        BitsRunFStmt (YRuleF3COG (P := P) (q := q) γ) Kf ∧
        LabRunStmtF (YRuleF3COG (P := P) (q := q) γ) Kw)
    (hD : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      DRSelStmtCxG (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3)) (QXFinal3.T3 P q)
        (QXFinal3.cBX q))
    (hc0 : 0 ≤ q.cO ∧ 0 ≤ q.cB ∧ 0 ≤ q.cW)
    (hc : (20 * q.cO + 2 * q.cB + 3 * q.cW + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2)
    (hKo : 3 * Ko + 8 * Kp ≤ q.cO) (hKb : 2 * Kf + Ko ≤ q.cB) (hKw : 2 * Kw ≤ q.cW) :
    ∀ γ, (QXFinal3.F3 P q).InRange γ →
      BXTheoremG (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q) := by
  intro γ hγ
  obtain ⟨K, Cw, ρw, hK0, hCw, hρ, hS, hWt, hFS⟩ := hW γ hγ
  obtain ⟨hOR, hPR, hBR, hLR⟩ := hRun γ hγ
  have hε := QXFinal.eps_X hγ
  have hfib : FiberBC (toLExpF (YRuleF3COG (P := P) (q := q) γ)) (QXFinal3.cBX q) :=
    fiber_of_splitF0 hK0 hS (keptF_of_kept hRec (kept_F3OG hγ)) hWt (fiberLenF_of_inj hFS)
      (budget_YRuleYCxG _ _ _ _ _ (by show (0 : ℝ) ≤ QPConstEx.CET2; norm_num [QPConstEx.CET2])
        (by show (0 : ℝ) ≤ QPConstEx.VT2; norm_num [QPConstEx.VT2])) (by rw [add_zero]; exact hCw)
      hρ hε.1 hε.2
      (QPConstEx.τT_pos _) (QPConstEx.τT_le_one _) QPConstEx.κT_pos.le
  have hflow : FlowBC (toLExpF (YRuleF3COG (P := P) (q := q) γ)) (QXFinal3.cBX q) :=
    flowStmt_of_partsF hO hB hOR hPR hBR hLR hKo hKb hKw
  have hsel := rows_dr_of_selCxG _ _ _ _ _ (sel_of_splitCxG _ _ _ _ _ (rowsAll_F3O γ hγ) (hD γ hγ))
  refine bx_of_yruleFG (YRuleF3COG (P := P) (q := q) γ) hfib hflow (rowsF_of_rows hRec hsel.1)
    (drF_of_drG hRec hsel.2) (QPBXW3.grade_one_F3 hγ) hc0 hc ?_ ?_
  · show (0 : ℝ) ≤ QPConstEx.CET2
    norm_num [QPConstEx.CET2]
  · show (0 : ℝ) ≤ QPConstEx.VT2
    norm_num [QPConstEx.VT2]

/-- **`BXTheoremG` for a general `q`** (`QPBXFAsm.bx_open_QF` with SEL-CERT on `D_c^{gap}`). Remaining:
PORT-RUN at `Kp`, BITS-RUN-F at `Kf` (at `YRuleF3CO`: they read the rule only through its cut), LAB-RUN-F at
`Kw` **at the rule `YRuleF3COG`** (it reads the keep selection), SEL-CERT on `D_c^{gap}`, and the conditions
on `q`'s count constants. -/
theorem bx_open_QG {Ko Kp Kf Kw : ℝ} (hKo151 : 151 ≤ Ko)
    (hc0 : 0 ≤ q.cO ∧ 0 ≤ q.cB ∧ 0 ≤ q.cW)
    (hc : (20 * q.cO + 2 * q.cB + 3 * q.cW + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2)
    (hKo : 3 * Ko + 8 * Kp ≤ q.cO) (hKb : 2 * Kf + Ko ≤ q.cB) (hKw : 2 * Kw ≤ q.cW)
    (hPR : ∀ γ, (QXFinal3.F3 P q).InRange γ → PortRunStmt (YRuleF3CO (P := P) (q := q) γ) Kp)
    (hBR : ∀ γ, (QXFinal3.F3 P q).InRange γ → BitsRunFStmt (YRuleF3CO (P := P) (q := q) γ) Kf)
    (hLR : ∀ γ, (QXFinal3.F3 P q).InRange γ → LabRunStmtF (YRuleF3COG (P := P) (q := q) γ) Kw)
    (hSG : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      SelCertGStmt (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3))
        (QXFinal3.T3 P q) QPBXY.kT) :
    ∀ γ, (QXFinal3.F3 P q).InRange γ →
      BXTheoremG (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q) :=
  bx_F3_QG (P := P) (q := q) (Ko := Ko) (Kp := Kp) (Kf := Kf) (Kw := Kw)
    (fun γ hγ => ⟨QPBXTCStruct.Kst, _, _, QPBXTCStruct.Kst_nonneg,
      (QPBXTCWeightCore.cw_le_16.trans (by norm_num [QPConstEx.CT2])),
      QPBXY.rho_row,
      QPBXTCStruct.struct_rule P q γ hγ _,
      weight0_ofCut (yRuleF3COG_cut γ)
        (QPBXTCWeightCore.weight0_F3O γ hγ (QPBXTCCresFin.spine_F3 hγ)
          (QPBXTCCresFin.coinc_F3 hγ _) QPBXTCWeightEq.wNEq
          (QPBXTCWeightLeaf.resOneCell_F3 hγ) (QPBXTCWeightLeaf.prefixSharp_F3 hγ)),
      QPBXEncFInj.codeInjF _⟩)
    QPBXEncFRec.recRowsF QPBXEncFOps.opsCF QPBXEncFBits.bitsCF
    (fun γ hγ => ⟨opsRun_ofCut (yRuleF3COG_cut γ)
        (QPBXRun.opsRun_F3O_K γ hγ (QPBXTCCresFin.spine_F3 hγ) (QPBXTCCresFin.coinc_F3 hγ _) hKo151),
      portRun_ofCut (yRuleF3COG_cut γ) (hPR γ hγ), bitsRunF_ofCut (yRuleF3COG_cut γ) (hBR γ hγ),
      hLR γ hγ⟩)
    (fun γ hγ => drSel_F3OG hγ (QPBXTCCresFin.spine_F3 hγ) (QPBXTCCresFin.coinc_F3 hγ _) (hSG γ hγ))
    hc0 hc hKo hKb hKw

end F3

end QPGateC

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QPGateC
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open QPBXTC CLEx QPBXEncF QPBXTCStop QPBXF
variable {P : DisorderLaw} {q : QXFinal3.Par}
open QPBXTCLink

def YRuleF3COGg (γ : ℝ) : YRuleC (QXFinal3.F3g Crec P q) γ :=
  YRuleYCxG (QXFinal3.F3g Crec P q) γ (cutYO (QXFinal3.F3g Crec P q) γ (2 / 3)) (QXFinal3.T3g Crec P q)
    (QXFinal3.cBXg Crec q)

end QPGateC
namespace QPGateC
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QPBXTC CLEx QPBXEncF QPBXTCStop QPBXF
variable {P : DisorderLaw} {q : QXFinal3.Par}
open QPBXTCLink

theorem yRuleF3COG_cutg (γ : ℝ) :
    (YRuleF3COGg Crec (P := P) (q := q) γ).cut = (YRuleF3COg Crec (P := P) (q := q) γ).cut := rfl

theorem kept_F3OGg {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ) :
    KeptStmtC (YRuleF3COGg Crec (P := P) (q := q) γ) :=
  QPBXTCKept.kept (fun ω L t g => QUWt.window_F3g hγ ω L t g) (QXFinal.eps_X hγ).1
    (QPConstEx.τT_pos _) _

theorem drSel_of_piecesxGg {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    {cut : CutFam (QXFinal3.F3g Crec P q) γ}
    (hTL : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx)
      (t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx), CapFail (QXFinal3.F3g Crec P q) γ L ω j i t →
        TL (QPBXY.rootT (QXFinal3.F3g Crec P q) γ L ω j i) (cut L ω j i t)
          (QPBXY.StopAt (QXFinal3.F3g Crec P q) γ (2 / 3) L ω j i) [] ((texCAt (QXFinal3.F3g Crec P q) γ ω L j).ord i))
    (hS : SelCertGStmt (QXFinal3.F3g Crec P q) γ cut (QXFinal3.T3g Crec P q) (QPBXY.kTg Crec)) :
    DRSelStmtCxG (QXFinal3.F3g Crec P q) γ cut (QXFinal3.T3g Crec P q) (QXFinal3.cBXg Crec q) := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := hS L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, ⟨Y⟩, hdr⟩ := hpv hf τ hτ hne
  obtain ⟨h1, h2⟩ := QUFinO.budget_of_ycertxg hγ hf (hTL L ω j i t hf) hτ keep Y
  exact ⟨keep, h1, h2, hdr⟩

theorem drSel_F3OGg {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (hSp : SpineStmt (QXFinal3.F3g Crec P q) γ) (hC : CoincStmt (QXFinal3.F3g Crec P q) γ (2 / 3))
    (hS : SelCertGStmt (QXFinal3.F3g Crec P q) γ (cutYO (QXFinal3.F3g Crec P q) γ (2 / 3))
      (QXFinal3.T3g Crec P q) (QPBXY.kTg Crec)) :
    DRSelStmtCxG (QXFinal3.F3g Crec P q) γ (cutYO (QXFinal3.F3g Crec P q) γ (2 / 3)) (QXFinal3.T3g Crec P q)
      (QXFinal3.cBXg Crec q) :=
  drSel_of_piecesxGg hγ (treeLink_F3O_ofg γ hγ hSp hC) hS

end QPGateC
