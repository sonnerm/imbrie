import imbrie.QRM7W8d
import imbrie.QCurrentTailBirth

/-!
# The low pending case at its actual retirement birth

The live-pending exception in W9G B3 is not a free support assumption.
For a pending record of the actual pass that is below the retirement
threshold, the source's retirement bit gives an actual committed birth.
`RP.rpst_asgPend_base` then puts the entire extent in that birth's quantum
core.  The projected prebirth exclusion consequently makes every labelled
term of this pending record passive on the chosen tail set.

This supplies the terminal step of the pending-history argument.  It does
not assert that an arbitrary zero-span child has already been traced to
such a pending record: the occurrence/path provenance is still required.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel BoundedMBL PX PX.PW PX.RS PX.RP QPRun QUBxTree QPBXTC QPBXTC.CEx QPBXTC.CLEx
  QPBXM QPBXW QPT2Cat QPT2Cover QPT2Code QPBXT QPBXTC QPBXTCStop
  QPBXTCCls I1OpStep

namespace QRM7.QCurrentTail

variable {L : ℕ}

/-- A genuinely disjoint supported operator preserves every tail label. -/
theorem dephase_fixed_of_support_disjoint {K S : Finset (Fin L)} {A : Op L}
    (support : MFI.SupportedOn S A) (disjoint : Disjoint K S) :
    dephase K A = A := by
  apply dephase_fixed_of_entries
  intro u v nz x hx
  have outside : x ∉ S := fun hs => Finset.disjoint_left.mp disjoint hx hs
  by_contra different
  exact nz (HeavyTail.apply_eq_zero_of_commute_z A x
    (support x outside (pauli 2)).symm u v different)

section Actual
variable {F : RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts}

/-- The existing labelled support invariant at the actual pass, before
the strong step.  This uses the source residual support theorem rather
than inferring support of labelled terms from support of their sum. -/
theorem actual_pass_lj2
    (legal : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    {ω : ImbrieModel.Disorder} (unit : AJGood.UnitBox ω) (s : ℕ) :
    LJ2 ((texCAt F γ ω L s).pass (F.Pr γ ω) s) := by
  have previous := lj2_texCAt legal unit L s
  have wf := (QPFacts.run_inv legal unit L s).1.wf
  have valid : (F.Pr γ ω).Valid := PX.SH.withRq_valid F.bp legal.valid
  have book : I1RPShell.Book (F.runAt γ ω L s).1 := QPBXTCRows.book_of_wf wf
  have residual : ∀ i ∈ Weak.sel (F.Pr γ ω) (F.runAt γ ω L s).1.st,
      MFI.SupportedOn ((F.runAt γ ω L s).1.st.part.phys
        (Weak.base (F.runAt γ ω L s).1.st i))
        (ceval (cresEx (F.Pr γ ω) s (texCAt F γ ω L s) i)) := by
    intro i hi
    rw [w8d_ceval_cresEx]
    exact PX.WeakB.R_supp valid wf hi
  exact lj2_pass (F.Pr γ ω) s book previous.2 residual previous.1

/-- A low record whose origin is retired is absorbed into an actual birth
core.  The source's P3/collar geometry discharges the extent inclusion. -/
theorem actual_low_retired_extent_in_core
    (legal : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    {ω : ImbrieModel.Disorder} (unit : AJGood.UnitBox ω) (s : ℕ)
    (q : (gpassZ (F.Pr γ ω) (F.runAt γ ω L s).1).st.pend.idx)
    (low : ((gpassZ (F.Pr γ ω) (F.runAt γ ω L s).1).st.pend.entry q).grade <
      (F.Pr γ ω).b (gpassZ (F.Pr γ ω) (F.runAt γ ω L s).1).st.k)
    (retired : (ruleDataG (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
      (gpassZ (F.Pr γ ω)) (F.runAt γ ω L s).1 (F.runAt γ ω L s).2).ret
        ((gpassZ (F.Pr γ ω) (F.runAt γ ω L s).1).orig q) = true) :
    ∃ τ : TIx L (bsG (F.Pr γ ω) F.par (F.gate γ ω L) (gpassZ (F.Pr γ ω))
      (F.runAt γ ω L s).1 (F.runAt γ ω L s).2),
      (gpassZ (F.Pr γ ω) (F.runAt γ ω L s).1).st.part.phys
        ((gpassZ (F.Pr γ ω) (F.runAt γ ω L s).1).st.pend.entry q).base ⊆ clip L (tB τ) := by
  let Pr := F.Pr γ ω
  let Y := (F.runAt γ ω L s).1
  let R := (F.runAt γ ω L s).2
  let gate := F.gate γ ω L
  have hret : decide ((gpassZ Pr Y).geo.live ((gpassZ Pr Y).orig q) = true ∧
      ∃ τ : TIdxG Pr F.par gate (gpassZ Pr) Y R,
        ((gpassZ Pr Y).geo.origin ((gpassZ Pr Y).orig q)).I ⊆ clip L (bCG τ)) = true := retired
  rw [decide_eq_true_eq] at hret
  obtain ⟨live, τ, covered⟩ := hret
  have assigned : AsgPend Pr (gpassZ Pr Y) (bCG τ) q := ⟨low, live, covered⟩
  have schedule : Sched Pr F.par := PX.SJ.withRq_sched F.bp (F.P γ) ω 0 legal.sched
  have inter : InterWF Pr ω 0 (gpassZ Pr Y).inter := QPCI.passZ_interWF legal unit L s
  have pending : PendInter Pr (gpassZ Pr Y) := QPCI.passZ_pendInter legal unit L s
  have registry : RInv F.par Y R := (QPFacts.run_inv legal unit L s).2.1
  exact ⟨τ, rpst_asgPend_base gate schedule inter pending registry τ q assigned⟩

/-- Under the existing projected prebirth test, the actual low record
retired after the node has its entire extent disjoint from the tail. -/
theorem actual_low_retired_extent_disjoint
    (legal : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    {ω : ImbrieModel.Disorder} (unit : AJGood.UnitBox ω) {j s : ℕ}
    (i : (St F γ ω L j).ord.idx) {σ : SInfo L} {K : Finset (Fin L)}
    (earlier : s < j) (clock : σ.clock ≤ s)
    (no : ¬ PrebProjN (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i)
      (F.P γ).s (histF F γ L ω j i) σ)
    (book : ∀ x ∈ K, x.val ∈ sitesN (St F γ ω L j) ((St F γ ω L j).ord.entry i).book)
    (hull : ∀ x ∈ K, QRL6.ProjHull (QUY1Tree.rootCell (St F γ ω L j))
      (repF F γ L ω j i) σ
      (piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) (x.val : ℤ)))
    (q : (gpassZ (F.Pr γ ω) (F.runAt γ ω L s).1).st.pend.idx)
    (low : ((gpassZ (F.Pr γ ω) (F.runAt γ ω L s).1).st.pend.entry q).grade <
      (F.Pr γ ω).b (gpassZ (F.Pr γ ω) (F.runAt γ ω L s).1).st.k)
    (retired : (ruleDataG (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
      (gpassZ (F.Pr γ ω)) (F.runAt γ ω L s).1 (F.runAt γ ω L s).2).ret
        ((gpassZ (F.Pr γ ω) (F.runAt γ ω L s).1).orig q) = true) :
    Disjoint K ((gpassZ (F.Pr γ ω) (F.runAt γ ω L s).1).st.part.phys
      ((gpassZ (F.Pr γ ω) (F.runAt γ ω L s).1).st.pend.entry q).base) := by
  obtain ⟨τ, inside⟩ := actual_low_retired_extent_in_core legal unit s q low retired
  exact Finset.disjoint_left.mpr fun x hx he =>
    Finset.disjoint_left.mp
      (actual_cores_disjoint_of_not_prebirth legal unit i earlier clock no book hull τ) hx (inside he)

/-- The pending retirement subcase of B3, term by term for the actual
labelled pass expression, with no assumption on the support of a label. -/
theorem actual_low_retired_labeling_fixed
    (legal : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    {ω : ImbrieModel.Disorder} (unit : AJGood.UnitBox ω) {j s : ℕ}
    (i : (St F γ ω L j).ord.idx) {σ : SInfo L} {K : Finset (Fin L)}
    (earlier : s < j) (clock : σ.clock ≤ s)
    (no : ¬ PrebProjN (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i)
      (F.P γ).s (histF F γ L ω j i) σ)
    (book : ∀ x ∈ K, x.val ∈ sitesN (St F γ ω L j) ((St F γ ω L j).ord.entry i).book)
    (hull : ∀ x ∈ K, QRL6.ProjHull (QUY1Tree.rootCell (St F γ ω L j))
      (repF F γ L ω j i) σ
      (piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) (x.val : ℤ)))
    (q : (gpassZ (F.Pr γ ω) (F.runAt γ ω L s).1).st.pend.idx)
    (low : ((gpassZ (F.Pr γ ω) (F.runAt γ ω L s).1).st.pend.entry q).grade <
      (F.Pr γ ω).b (gpassZ (F.Pr γ ω) (F.runAt γ ω L s).1).st.k)
    (retired : (ruleDataG (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
      (gpassZ (F.Pr γ ω)) (F.runAt γ ω L s).1 (F.runAt γ ω L s).2).ret
        ((gpassZ (F.Pr γ ω) (F.runAt γ ω L s).1).orig q) = true)
    (cut : Note L → Bool) (τ : CLEx L)
    (label : τ ∈ labelingsC (stdPlanC cut) (((texCAt F γ ω L s).pass (F.Pr γ ω) s).pend q)) :
    dephase K (lEvalC τ) = lEvalC τ := by
  exact dephase_fixed_of_support_disjoint
    ((actual_pass_lj2 legal unit s).pend q cut τ label)
    (actual_low_retired_extent_disjoint legal unit i earlier clock no book hull q low retired)

end Actual

#print axioms actual_pass_lj2
#print axioms actual_low_retired_extent_in_core
#print axioms actual_low_retired_extent_disjoint
#print axioms actual_low_retired_labeling_fixed

end QRM7.QCurrentTail
