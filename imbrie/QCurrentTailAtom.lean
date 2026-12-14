import imbrie.QCurrentTailAlgebra

/-!
# Every labelled atom factor of the actual run is diagonal

The physical atoms are diagonal, but that fact alone would not justify
diagonality term by term after expanding their expressions. The actual
atom expression grammar does justify it: atoms start at diagonal leaves,
are carried unchanged, are created by an outer `pinch`, or are born as a
diagonal table leaf. Notes, including opaque cuts, preserve this grammar.

Thus every labelled atom factor is passive on every computational site
set. This discharges the atom/connector sibling case of the tail argument
without a small-mass premise. It does not assert that every zero-span
ordinary or pending subtree is an atom factor.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel BoundedMBL PX PX.PW PX.RS PX.RP QPRun
  QPBXM QPBXW QPT2Cat QPT2Cover QPT2Code QPBXT QPBXTC

namespace QRM7.QCurrentTail

variable {L : ℕ}

/-- The exact atom grammar of the canonical expression transport. -/
inductive AtomDiagForm : CEx L → Prop
  | leaf {kind : LeafKind} {A : Op L} : A.IsDiag → AtomDiagForm (.leaf kind A)
  | pinch (e : CEx L) : AtomDiagForm (.pinch e)
  | note {m : Note L} {e : CEx L} : AtomDiagForm e → AtomDiagForm (.note m e)

theorem AtomDiagForm.value {e : CEx L} (form : AtomDiagForm e) : (CEx.ceval e).IsDiag := by
  induction form with
  | leaf diag => exact diag
  | pinch e => exact WeakB.pinch_isDiag (CEx.ceval e)
  | note _ ih => exact ih

/-- Diagonality is termwise for every cut of an actual atom form. -/
theorem AtomDiagForm.labelled {e : CEx L} (form : AtomDiagForm e)
    (cut : Note L → Bool) : ∀ τ ∈ labelingsC (stdPlanC cut) e, (CLEx.lEvalC τ).IsDiag := by
  induction form with
  | leaf diag =>
    intro τ mem
    simp only [labelingsC, List.mem_singleton] at mem
    subst τ
    exact diag
  | pinch e =>
    intro τ mem
    simp only [labelingsC, List.mem_flatMap, List.mem_map] at mem
    obtain ⟨w, _, a, _, rfl⟩ := mem
    exact WeakB.pinch_isDiag _
  | @note m e form ih =>
    intro τ mem
    by_cases stop : (stdPlanC cut).cut m = true
    · simp only [labelingsC, stop, ↓reduceIte, List.mem_singleton] at mem
      subst τ
      exact form.value
    · simp only [labelingsC, stop, Bool.false_eq_true, ↓reduceIte,
        List.mem_flatMap, List.mem_map] at mem
      obtain ⟨w, _, a, ha, rfl⟩ := mem
      have empty : (stdPlanC cut).kidSites (.note m e) 0 = ∅ := rfl
      simp only [CLEx.lEvalC, UKind.op, empty, w8_cmp_empty]
      exact ih a ha

theorem atomDiagForm_start (Y : GState L) (diag : ∀ a, (Y.st.atom a).op.IsDiag) :
    ∀ a, AtomDiagForm ((CExP.start Y).atom a) :=
  fun a => .note (.leaf (diag a))

theorem atomDiagForm_pass (P : Params) (j : ℕ) {Y : GState L} {e : CExP Y}
    (form : ∀ a, AtomDiagForm (e.atom a)) :
    ∀ a, AtomDiagForm ((e.pass P j).atom a) := by
  rintro (a | i)
  · exact .note (form a)
  · exact .note (.pinch (e.ord i.1))

theorem atomDiagForm_step {Z : GState L} {e : CExP Z} (g : GData Z)
    (form : ∀ a, AtomDiagForm (e.atom a)) (diag : ∀ τ, (g.Ftab τ).IsDiag) :
    ∀ a, AtomDiagForm ((e.step g).atom a) := by
  rintro (a | τ)
  · exact .note (form a.1)
  · exact .note (.leaf (diag τ))

/-- The grammar is preserved along the existing `texCW` transport. -/
theorem atomDiagForm_texCW (P : Params) (par : PP.RegParams) (D : Diag L)
    (gate : GateRule L) (Y0 : GState L) (R0 : PP.Reg)
    (diag : ∀ j a, (((runStW P par D gate Y0 R0 j).1).st.atom a).op.IsDiag) :
    ∀ j a, AtomDiagForm ((texCW P par D gate Y0 R0 j).atom a)
  | 0, a => atomDiagForm_start Y0 (diag 0) a
  | j + 1, a => by
    apply atomDiagForm_step _ (atomDiagForm_pass P j (atomDiagForm_texCW P par D gate Y0 R0 diag j))
    intro τ
    exact diag (j + 1) (Sum.inr τ)

section Actual
variable {F : RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts}

/-- Every atom expression of the actual legal run has the diagonal form.
The diagonal-table input is discharged by the existing run invariant. -/
theorem atomDiagForm_texCAt
    (legal : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    {ω : ImbrieModel.Disorder} (unit : AJGood.UnitBox ω) (j : ℕ)
    (a : (St F γ ω L j).aIdx) : AtomDiagForm ((texCAt F γ ω L j).atom a) := by
  apply atomDiagForm_texCW
  intro n b
  exact (QPFacts.run_inv legal unit L n).1.wf.j9.diag b

/-- **Actual atom/connector passivity, term by term, every cut.** -/
theorem actual_atom_labeling_isDiag
    (legal : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    {ω : ImbrieModel.Disorder} (unit : AJGood.UnitBox ω) (j : ℕ)
    (a : (St F γ ω L j).aIdx) (cut : Note L → Bool)
    (τ : CLEx L) (mem : τ ∈ labelingsC (stdPlanC cut) ((texCAt F γ ω L j).atom a)) :
    (CLEx.lEvalC τ).IsDiag :=
  (atomDiagForm_texCAt legal unit j a).labelled cut τ mem

theorem dephase_fixed_of_isDiag {A : Op L} (diag : A.IsDiag) (K : Finset (Fin L)) :
    dephase K A = A := by
  apply dephase_fixed_of_entries
  intro s t nz x _
  have eq : s = t := by
    by_contra different
    exact nz (diag different)
  exact congrFun eq x

/-- The actual atom-labelled factor is passive on every chosen tail set. -/
theorem actual_atom_labeling_fixed_dephase
    (legal : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    {ω : ImbrieModel.Disorder} (unit : AJGood.UnitBox ω) (j : ℕ)
    (a : (St F γ ω L j).aIdx) (cut : Note L → Bool)
    (τ : CLEx L) (mem : τ ∈ labelingsC (stdPlanC cut) ((texCAt F γ ω L j).atom a))
    (K : Finset (Fin L)) : dephase K (CLEx.lEvalC τ) = CLEx.lEvalC τ :=
  dephase_fixed_of_isDiag (actual_atom_labeling_isDiag legal unit j a cut τ mem) K

end Actual

#print axioms AtomDiagForm.labelled
#print axioms atomDiagForm_texCAt
#print axioms actual_atom_labeling_isDiag
#print axioms actual_atom_labeling_fixed_dephase

end QRM7.QCurrentTail
