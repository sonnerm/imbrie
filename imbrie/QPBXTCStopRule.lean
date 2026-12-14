import imbrie.QPBXMEx
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QPBXTermsCRec
import imbrie.QPBXTermsCAsm

/-! # QPBXTCStopRule · Y's cut with the crowd clause guarded by the root spine (package STOP-G)

Round QA (2026-12-08), package **STOP-G**; log `QP_STOPG_log.md`, handoff `handoff_STOPG.md`.
The defect this file repairs is proved in `QPBXTCStopDefect.lean`.

**The defect.** `QPBXY.StopNote` guards *both* clauses by `m.grade < n` (`n` the root's grade). For
the crowd clause this compares the crowded record's *original* grade `n_g` with `n`, while the
root's tree (and its mass `n`) only carries the *paid* grade `P_g ≤ ⌊β n_g⌋`. A root word with a
small seed and a crowded colleague has `n = s + P_g + Σ p_C ≤ n_g`, so `cutY` leaves the crowded
output uncut and `TL` (TREE-LINK) fails at the crowd leaf (`QPBXTCStopDefect.tl_colleague_crowd`,
`not_treeLink_of_gap`).

**The fix** (`StopNoteG`, `cutYG`). The weak-stop clause is unchanged (grade guard kept: a keyed AT
node strictly below the root has mass `< n`, so the guard only excludes the root position). The
crowd clause is guarded by **"`m` is not a note of the root's spine"** (`rootSpine`: the notes met
from the root record's expression downwards through `note`/`conj` wrappers, i.e. the stamps of the
root record itself at every pass and step it was carried through). Why this guard and not none:
the crowd clause is note-level (clock and sites), and the root word's creation stamp can carry the
clock and the sites of its own crowded colleague (same pass; seed and connectors inside `Σ_g`); with
no guard the root would be cut. Why not `m.grade ≠ n`: a crowded colleague can have `n_g = n`.
**The rule.** Everything of `QPBXTermsCAsm` §§3–5, 8 that hard-codes `QPBXY.cutY` is restated here
for an arbitrary cut family `cut` (`YRuleYCx`, `SelStmtCx`, `RowsAllStmtCx`, `DRSelStmtCx`, …).
The new rule at `F3` is `YRuleF3CG := YRuleYCx (cutYG …)`; it differs from `YRuleF3C` in the cut
only (keep/pivot are the same choice construction over the new terms). `rows_dr_of_selCx`,
`ers_budgetCx`, `budget_YRuleYCx`, `sel_of_splitCx` are proved for every cut family. TREE-LINK at
the new cut: `TreeLinkStmtCG`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPBXM QPT2Cover QPBXT QPBXTC

namespace QPBXTCStop

open CLEx

/-! ## 1. The root spine and the corrected stop predicate -/

/-- **The spine of an expression**: the notes met through `note` and `conj` wrappers (for a
record's expression: its own stamps at every pass and step it was carried through). -/
def rootSpine {L : ℕ} : CEx L → List (Note L)
  | .note m e => m :: rootSpine e
  | .conj _ e => rootSpine e
  | _ => []

/-- **The corrected stop predicate, abstractly**: the weak-stop clause as before; the crowd clause
guarded by "not on the root spine `sp`" instead of by the grade. -/
def StopNoteGAbs {L : ℕ} (t : QUBxTree.AT) (Cls : List ℕ → Prop) (n : ℕ) (sp : List (Note L))
    (m : Note L) : Prop :=
  (m.grade < n ∧ ∃ p y, QUY1Tree.sub t p = some y ∧ QPBXY.atKey y = some (QPBXY.noteKey m) ∧ Cls p) ∨
    (m ∉ sp ∧ ∃ p mass, QUY1Tree.sub t p = some (.leaf .crowd mass m.k (QPBXY.natSites m.sites)))

section Cut
variable (F : QPRun.RuleFam) (γ θ : ℝ)

/-- The root spine of the root principal `i` after `j` steps. -/
def spineAt (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) : List (Note L) :=
  rootSpine ((texCAt F γ ω L j).ord i)

/-- **The corrected stop note**: a weak-stop note of grade below the root's, or the note of a
crowded output of the root's actual tree that is not a stamp of the root record itself. -/
def StopNoteG (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (m : Note L) : Prop :=
  StopNoteGAbs (QPBXY.rootT F γ L ω j i) (QPBXY.StopAt F γ θ L ω j i) (grade F γ ω L j i)
    (spineAt F γ L ω j i) m

/-- **Y's corrected cut** at the shell `(i, t)` (note-only, as `QPBXY.cutY`). -/
def cutYG (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (_t : ShellIx (St F γ ω L j).aIdx) (m : Note L) : Bool :=
  decide (StopNoteG F γ θ L ω j i m)

variable {F γ θ}

/-- **The corrected cut cuts every crowded output off the root spine** (what `TL.crowd` needs). -/
theorem cutYG_crowd {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} {m : Note L} {p : List ℕ} {ms : ℕ}
    (hsp : m ∉ spineAt F γ L ω j i)
    (hs : QUY1Tree.sub (QPBXY.rootT F γ L ω j i) p =
      some (.leaf .crowd ms m.k (QPBXY.natSites m.sites))) :
    cutYG F γ θ L ω j i t m = true :=
  decide_eq_true (Or.inr ⟨hsp, p, ms, hs⟩)

end Cut

/-! ## 2. Y's rule over `CLEx` for an arbitrary cut family -/

/-- A cut family: per actual shell, a note-level cut. -/
abbrev CutFam (F : QPRun.RuleFam) (γ : ℝ) : Type :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (_i : (St F γ ω L j).ord.idx)
    (_t : ShellIx (St F γ ω L j).aIdx), Note L → Bool

section Sel
variable (F : QPRun.RuleFam) (γ : ℝ) (cut : CutFam F γ) (T2 : QPT2Cat.T2Par) (c : QPBX.Consts)

/-- The terms of the cut `cut` at a shell, connectors exposed. -/
def ltYCx (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) : List (CLEx L) :=
  labelingsC (stdPlanC (cut L ω j i t)) (texShellAtC F γ ω L j i t)

def PivGoodCx (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (pv : PX.FH.BirthRec → Bool) : Prop :=
  CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
    ∃ keep, SelOKC F γ T2 c L ω j i pv τ keep

/-- Y's pivot selection over `CLEx` at the cut `cut` (fallback: every birth). -/
def pivYCx (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) : PX.FH.BirthRec → Bool :=
  if h : ∃ pv, PivGoodCx F γ cut T2 c L ω j i t pv then Classical.choose h else fun _ => true

/-- Y's kept/erased status over `CLEx` at the cut `cut` (fallback: keep every row). -/
def keepYCx (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) : SInfo L → Bool :=
  if h : ∃ keep, SelOKC F γ T2 c L ω j i (pivYCx F γ cut T2 c L ω j i t) τ keep then
    Classical.choose h
  else fun _ => true

/-- **Y's rule over `CLEx` at the cut `cut`.** -/
def YRuleYCx : YRuleC F γ where
  cut := cut
  keep := keepYCx F γ cut T2 c
  piv := pivYCx F γ cut T2 c

/-- The existence statement behind ROWS and DR at the cut `cut`. -/
def SelStmtCx : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), ∃ pv, PivGoodCx F γ cut T2 c L ω j i t pv

theorem selOK_of_selCx (h : SelStmtCx F γ cut T2 c) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpC (YRuleYCx F γ cut T2 c)) L ω j i t) :
    SelOKC F γ T2 c L ω j i (pivYCx F γ cut T2 c L ω j i t) τ (keepYCx F γ cut T2 c L ω j i t τ) := by
  have hm := List.mem_filter.mp hτ
  have hne : lEvalC τ ≠ 0 := of_decide_eq_true hm.2
  have hex : ∃ pv, PivGoodCx F γ cut T2 c L ω j i t pv := h L ω j i t
  have hp : PivGoodCx F γ cut T2 c L ω j i t (pivYCx F γ cut T2 c L ω j i t) := by
    unfold pivYCx
    split_ifs
    exact Classical.choose_spec hex
  have hk : ∃ keep, SelOKC F γ T2 c L ω j i (pivYCx F γ cut T2 c L ω j i t) τ keep :=
    hp hf τ hm.1 hne
  unfold keepYCx
  split_ifs
  exact Classical.choose_spec hk

/-- **ROWS and DR at the rule of the cut `cut` from `SelStmtCx`.** -/
theorem rows_dr_of_selCx (h : SelStmtCx F γ cut T2 c) :
    RowsStmtC (YRuleYCx F γ cut T2 c) ∧ DRStmtC T2 (YRuleYCx F γ cut T2 c) :=
  ⟨fun _ _ _ _ _ hf _ hτ => (selOK_of_selCx F γ cut T2 c h hf hτ).rows,
    fun _ _ _ _ _ hf _ hτ => (selOK_of_selCx F γ cut T2 c h hf hτ).dr⟩

/-- **The erased budget at the cut `cut`, for every term** (chosen selection or fallback). -/
theorem ers_budgetCx (hCE : 0 ≤ c.CE) (hV : 0 ≤ c.V) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) :
    (((ersOfC F γ L ω (keepYCx F γ cut T2 c L ω j i t τ) τ).sum : ℕ) : ℝ) ≤
        c.CE * grade F γ ω L j i ∧
      ((ersOfC F γ L ω (keepYCx F γ cut T2 c L ω j i t τ) τ).length : ℝ) ≤
        c.V * grade F γ ω L j i := by
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  unfold keepYCx
  split_ifs with hk
  · exact ⟨(Classical.choose_spec hk).sum_le, (Classical.choose_spec hk).len_le⟩
  · show (((QPBXY.ersOf F γ L ω (fun _ => true) (toL τ)).sum : ℕ) : ℝ) ≤ _ ∧
      ((QPBXY.ersOf F γ L ω (fun _ => true) (toL τ)).length : ℝ) ≤ _
    rw [QPBXY.ersOf_true]
    simp only [List.sum_nil, Nat.cast_zero, List.length_nil]
    exact ⟨mul_nonneg hCE hn, mul_nonneg hV hn⟩

/-- **The budget piece holds at the rule of every cut.** -/
theorem budget_YRuleYCx (hCE : 0 ≤ c.CE) (hV : 0 ≤ c.V) :
    BudgetStmtC (YRuleYCx F γ cut T2 c) c :=
  fun L ω j i t τ => ers_budgetCx F γ cut T2 c hCE hV L ω j i t τ

/-- **ROWS-ALL** at the cut `cut`. -/
def RowsAllStmtCx : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t,
        ∀ p ∈ shellRows (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ),
          ∀ r ∈ p.2, QPRLT2.RowOK F γ L ω j i r

/-- **ROWS-ALL for every cut** (the form in which a cut-generic proof of ROWS-ALL transfers). -/
def RowsAllEveryCutStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ (cut' : Note L → Bool),
      ∀ τ ∈ labelingsC (stdPlanC cut') (texShellAtC F γ ω L j i t),
        ∀ p ∈ shellRows (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ),
          ∀ r ∈ p.2, QPRLT2.RowOK F γ L ω j i r

theorem rowsAllCx_of_every (h : RowsAllEveryCutStmt F γ) : RowsAllStmtCx F γ cut :=
  fun L ω j i t hf τ hτ => h L ω j i t hf (cut L ω j i t) τ hτ

/-- **DR-SEL** at the cut `cut`. -/
def DRSelStmtCx : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), ∃ pv : PX.FH.BirthRec → Bool,
      CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ keep : SInfo L → Bool,
          (((ersOfC F γ L ω keep τ).sum : ℕ) : ℝ) ≤ c.CE * grade F γ ω L j i ∧
          ((ersOfC F γ L ω keep τ).length : ℝ) ≤ c.V * grade F γ ω L j i ∧
          QPDR.KeptRowsDR T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
            (QPT2Cat.toClass (QPBX.recSt F γ L ω j i (codeOfC F γ L ω j i pv keep τ)))

/-- The kept rows of any selection are `RowOK`, from ROWS-ALL and REC-CC (proved). -/
theorem rowOK_of_allCx (hA : RowsAllStmtCx F γ cut) {L : ℕ} {ω : Disorder}
    {j : ℕ} {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    (hf : CapFail F γ L ω j i t) {τ : CLEx L} (hτ : τ ∈ ltYCx F γ cut L ω j i t)
    (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool) :
    ∀ r ∈ QPBX.keptRows F γ L ω j i (codeOfC F γ L ω j i pv keep τ),
      QPRLT2.RowOK F γ L ω j i r := by
  intro r hr
  have hp := hRecRowsCC F γ L ω j i t (cut L ω j i t) (fun σ _ => keep σ)
    (QPBXY.pivOf F γ L ω j i pv) τ hτ
  have hr' : r ∈ keptRowsOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => keep σ) (toL τ) :=
    hp.subset hr
  obtain ⟨p, hp1, hp2⟩ := List.mem_flatMap.mp hr'
  exact hA L ω j i t hf τ hτ p hp1 r (List.mem_of_mem_filter hp2)

/-- **`SelStmtCx` from ROWS-ALL and DR-SEL** (REC-CC proved). -/
theorem sel_of_splitCx (hA : RowsAllStmtCx F γ cut) (hD : DRSelStmtCx F γ cut T2 c) :
    SelStmtCx F γ cut T2 c := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := hD L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, h1, h2, h3⟩ := hpv hf τ hτ hne
  exact ⟨keep, ⟨h1, h2, rowOK_of_allCx F γ cut hA hf hτ pv keep, h3⟩⟩

end Sel

/-! ## 3. The corrected rule at `F3` -/

section F3
variable (P : DisorderLaw) (q : QXFinal3.Par)

/-- **Y's corrected rule over `CLEx` at `F3`**: the cut `cutYG` at `θ = 2/3`, DR parameters
`T3 P q`, constants `cBX q`; otherwise the construction of `YRuleF3C`. -/
def YRuleF3CG (γ : ℝ) : YRuleC (QXFinal3.F3 P q) γ :=
  YRuleYCx (QXFinal3.F3 P q) γ (cutYG (QXFinal3.F3 P q) γ (2 / 3)) (QXFinal3.T3 P q) (QXFinal3.cBX q)

end F3

/-! ## 4. TREE-LINK at the corrected cut -/

/-- **TREE-LINK (Y8) at the corrected cut**: `QPBXTC.TreeLinkStmtC` with `cutYG` for `cutY`. -/
def TreeLinkStmtCG (F : QPRun.RuleFam) (γ θ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      TL (QPBXY.rootT F γ L ω j i) (cutYG F γ θ L ω j i t) (QPBXY.StopAt F γ θ L ω j i) []
        ((texCAt F γ ω L j).ord i)

end QPBXTCStop
