import imbrie.QFEgNeed
import imbrie.QPBXTCCert
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPFRow
import imbrie.QPFRowII
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover
import imbrie.QUO2aRun

/-! # QFEgSep · the three classes of births outside the frozen set `T` of the cone-demoted row

Round four, `enggeo` track, task `eg-sep` (Sonnet). New file; nothing existing is edited. Log: `QF_EG_eg-sep.md`.

At the row of record `ρ = QRM12N.rowC T F γ sp L e c h` the route `QRRA.routeAC ρ` freezes the births `b` with
`ρ.tst b ↔ bixRec b ∈ c.piv ∧ inCone sp h b` (`tst_iff`, by `Iff.rfl`). `QFEgNeed.SepAll` asks that every birth
OUTSIDE this set may be frozen at the base point's rotations. This file records the case split of the births
outside `T` (statement of record; pure logic) and two facts about the record map (`recC`):

* `recC_piv`: `(recC … pv keep τ).piv = locHist.filter (pivOf pv)` (via `QPT2Code.run_prog`);
* `recC_piv_nil`: for the pivot rule `pv = fun _ => false` no birth of the history is a pivot, so every in-`Q`
  birth is a non-pivot (Q-E2 has a positive answer for the quantifier `AllRec` in `QFInrSepII.SepRec`: `pv` is
  universally quantified there).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel QUO2aRun QPFRow QPRun QPBXTCCert QPT2Cat

namespace QFEgSep

/-! ## 1. The classes of births outside `T` -/

section Classes
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (sp : ℕ → ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) (h : KRow)

/-- The frozen births of the row of record: `T b` of the route. -/
abbrev Tset (b : Bix) : Prop := (QRM12N.rowC T F γ sp L e c h).tst b

/-- The route's frozen set is pivot and in the read cone (`Iff.rfl`). -/
theorem tst_iff (b : Bix) : Tset T F γ sp L e c h b ↔ (bixRec b ∈ c.piv ∧ QRM12.inCone sp h b) := Iff.rfl

/-- The route's frozen set is the demoted row's tested set. -/
theorem routeAC_T (b : Bix) :
    (QRRA.routeAC (QRM12N.rowC T F γ sp L e c h)).T b ↔ Tset T F γ sp L e c h b := Iff.rfl

/-- **Class (i): ring births** (`QFInrSepII.RingQ`): the birth box is not inside `Qu e`. -/
abbrev ClsRing (b : Bix) : Prop := QFInrSepII.RingQ F γ L e b

/-- **Class (ii): in-`Q` non-pivots (Q-E2)**: not a ring birth, not a recorded pivot of the class. -/
def ClsNonPiv (b : Bix) : Prop := ¬ QFInrSepII.RingQ F γ L e b ∧ bixRec b ∉ c.piv

/-- **Class (iii): pivots outside the read cone**: not a ring birth, a recorded pivot, not in `inCone`. -/
def ClsOutCone (b : Bix) : Prop :=
  ¬ QFInrSepII.RingQ F γ L e b ∧ bixRec b ∈ c.piv ∧ ¬ QRM12.inCone sp h b

/-- **The case split (pure logic)**: every birth is in `T` or in one of the three classes. -/
theorem cases_three (b : Bix) :
    Tset T F γ sp L e c h b ∨ ClsRing F γ L e b ∨ ClsNonPiv F γ L e c b ∨ ClsOutCone F γ sp L e c h b := by
  by_cases hr : QFInrSepII.RingQ F γ L e b
  · exact Or.inr (Or.inl hr)
  · by_cases hp : bixRec b ∈ c.piv
    · by_cases hc : QRM12.inCone sp h b
      · exact Or.inl ((tst_iff T F γ sp L e c h b).2 ⟨hp, hc⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hr, hp, hc⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hr, hp⟩))

/-- **Disjointness.** The three classes are pairwise disjoint, and `T` is disjoint from the two classes that
the route's own conditions exclude (non-pivots, pivots outside the cone). `T` and the ring class are NOT
disjoint for an abstract `T2Class` (`T` does not read `RingQ`); at an actual record every pivot is `BoxOK`, hence
in-`Q` (`recC_piv_boxOK` below), and then they are. -/
theorem classes_disjoint (b : Bix) :
    (Tset T F γ sp L e c h b → ¬ ClsNonPiv F γ L e c b ∧ ¬ ClsOutCone F γ sp L e c h b) ∧
      (ClsRing F γ L e b → ¬ ClsNonPiv F γ L e c b ∧ ¬ ClsOutCone F γ sp L e c h b) ∧
      (ClsNonPiv F γ L e c b → ¬ ClsOutCone F γ sp L e c h b) := by
  refine ⟨fun ht => ?_, fun hr => ?_, fun hn => ?_⟩
  · exact ⟨fun hn => hn.2 ((tst_iff T F γ sp L e c h b).1 ht).1,
      fun ho => ho.2.2 ((tst_iff T F γ sp L e c h b).1 ht).2⟩
  · exact ⟨fun hn => hn.1 hr, fun ho => ho.1 hr⟩
  · exact fun ho => hn.2 ho.2.1

/-! ## 2. `SepAll` from `SepRow` at the three classes -/

/-- **`SepAll` from `SepRow` at the union of the three classes** (the union covers everything outside `T`). -/
theorem sepAll_of_three {Pr : ((QRM12N.rowC T F γ sp L e c h).κ → ℝ) → ((QRM12N.rowC T F γ sp L e c h).κ → ℝ) → Prop}
    (hs : QFInrSepII.SepRow (QRRA.routeAC (QRM12N.rowC T F γ sp L e c h)) Pr
      (fun b => ClsRing F γ L e b ∨ ClsNonPiv F γ L e c b ∨ ClsOutCone F γ sp L e c h b)) :
    QFEgNeed.SepAll (QRRA.routeAC (QRM12N.rowC T F γ sp L e c h)) Pr :=
  QFEgNeed.sepAll_of_sepRow (fun b => by
    rcases cases_three T F γ sp L e c h b with ht | hr | hn | ho
    · exact Or.inl ht
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr (Or.inl hn))
    · exact Or.inr (Or.inr (Or.inr ho))) hs

/-- **`SepAll` from `SepRow` at the ring set `¬ T`** (the coarsest cover; equals the union of the three classes
by `cases_three`). -/
theorem sepAll_of_notT {Pr : ((QRM12N.rowC T F γ sp L e c h).κ → ℝ) → ((QRM12N.rowC T F γ sp L e c h).κ → ℝ) → Prop}
    (hs : QFInrSepII.SepRow (QRRA.routeAC (QRM12N.rowC T F γ sp L e c h)) Pr
      (fun b => ¬ Tset T F γ sp L e c h b)) :
    QFEgNeed.SepAll (QRRA.routeAC (QRM12N.rowC T F γ sp L e c h)) Pr :=
  QFEgNeed.sepAll_of_sepRow (fun b => by
    by_cases ht : Tset T F γ sp L e c h b
    · exact Or.inl ht
    · exact Or.inr ht) hs

/-- Every birth outside `T` is in one of the three classes (the other direction needs `T` to avoid the ring
class, which holds at actual records only). -/
theorem three_of_notT (b : Bix) (hn : ¬ Tset T F γ sp L e c h b) :
    ClsRing F γ L e b ∨ ClsNonPiv F γ L e c b ∨ ClsOutCone F γ sp L e c h b := by
  rcases cases_three T F γ sp L e c h b with ht | h2
  · exact absurd ht hn
  · exact h2

end Classes

/-! ## 3. The pivots of the record map (Q-E2) -/

section Rec
open QPT2Cover QPT2Code QPBXT QPBXTC
variable (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)

/-- **The pivots of a record class are the history filtered by the pivot rule `pivOf pv`.** (`recC` is
`toClass (recSt …)`; `QPT2Code.run_prog`.) -/
theorem recC_piv (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool) (τ : CLEx L) :
    (recC F γ L ω j i pv keep τ).piv =
      (locHist F γ L ω j (key F γ ω L j i)).filter (QPBXY.pivOf F γ L ω j i pv) := by
  obtain ⟨s, hs, -, -, hp⟩ := run_prog F γ L ω j (key F γ ω L j i)
    (codeOfC F γ L ω j i pv keep τ)
  have e := QPBX.recSt_eq (F := F) (γ := γ) (i := i) hs
  show (QPBX.recSt F γ L ω j i (codeOfC F γ L ω j i pv keep τ)).piv = _
  rw [e, hp]
  rfl

/-- The history of a record class is the actual local history. -/
theorem recC_hist (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool) (τ : CLEx L) :
    (recC F γ L ω j i pv keep τ).hist = locHist F γ L ω j (key F γ ω L j i) := by
  obtain ⟨s, hs, -, hh, -⟩ := run_prog F γ L ω j (key F γ ω L j i)
    (codeOfC F γ L ω j i pv keep τ)
  have e := QPBX.recSt_eq (F := F) (γ := γ) (i := i) hs
  show (QPBX.recSt F γ L ω j i (codeOfC F γ L ω j i pv keep τ)).hist = _
  rw [e, hh]

/-- **A pivot is a history birth with `BoxOK`** (every birth of the history at its clock and interval has its
box inside `Qu e`; in particular the pivot itself is not a ring birth). -/
theorem recC_piv_boxOK (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool) (τ : CLEx L)
    {b : PX.FH.BirthRec} (hb : b ∈ (recC F γ L ω j i pv keep τ).piv) :
    b ∈ (recC F γ L ω j i pv keep τ).hist ∧ pv b = true ∧
      QUBxRowsRef.BoxOK F γ L ω j (key F γ ω L j i) b := by
  rw [recC_piv] at hb
  obtain ⟨hh, hp⟩ := List.mem_filter.1 hb
  rw [recC_hist]
  simp only [QPBXY.pivOf, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨hh, hp.1, hp.2⟩

/-- **With the pivot rule `pv = fun _ => false` the class has no pivots**: every birth of the history, inside
`Qu e` or not, is a non-pivot, and the route of the row freezes nothing. (`pv` is universally quantified in
`AllRec`, hence in `QFInrSepII.SepRec`.) -/
theorem recC_piv_nil (keep : SInfo L → Bool) (τ : CLEx L) :
    (recC F γ L ω j i (fun _ => false) keep τ).piv = [] := by
  rw [recC_piv]
  simp [QPBXY.pivOf]

/-- **At the record with no pivots, the row of record freezes no birth**: `T = ∅`, every birth is outside `T`. -/
theorem tst_false_of_piv_nil (T : T2Par) (γ' : ℝ) (sp : ℕ → ℝ) {L' : ℕ} {e : CD.Key} {c : T2Class}
    (F' : RuleFam) (h : KRow) (hp : c.piv = []) (b : Bix) :
    ¬ Tset T F' γ' sp L' e c h b := by
  intro ht
  have := ((tst_iff T F' γ' sp L' e c h b).1 ht).1
  rw [hp] at this
  exact absurd this (List.not_mem_nil)

end Rec

end QFEgSep
