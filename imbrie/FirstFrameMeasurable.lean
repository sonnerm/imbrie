import imbrie.FirstGeneratorResponse
import imbrie.ClearSweep
import imbrie.ScaleOne

/-! # The deterministic first physical frame and its measurable diagonal

The ordered product uses the same noncomputable bare gates and the same
finite mask as the first singleton repair. The bulk factor is the matrix
exponential of the actual accepted first generator.
-/

noncomputable section
open MBL MBL.Imbrie BoundedMBL BoundedMBL.Multiscale Matrix NormedSpace MeasureTheory
open ImbrieModel.ParallelRepair
open scoped Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FirstField
variable {L : ℕ}
private abbrev Sample := ImbrieModel.Disorder

theorem measurable_regular (ε : ℝ) (o : ℤ) (j : Fin L) :
    MeasurableSet {ω : Sample | j ∈ regularSites L o ε ω} := by
  simp only [regularSites,Finset.mem_filter,Finset.mem_univ,true_and]
  exact (measurable_site_resonant ε (o+(j.val:ℤ))).compl

private theorem term_continuous (γ : ℝ) (o : ℤ) (j : Fin L) :
    Continuous (fun ω : Sample => flipTerm γ ω o j) := by unfold flipTerm transverse; fun_prop

theorem bareFlips_bank (γ : ℝ) (o : ℤ) (L : ℕ) :
    ClearDiagonalField.MeasurableBank (fun ω => bareFlips γ ω o L) :=
  ⟨fun j => (term_continuous γ o j).measurable,fun j S => MeasurableSet.const ({j} = S)⟩

theorem accepted_bank (γ ε : ℝ) (o : ℤ) (L : ℕ) :
    ClearDiagonalField.MeasurableBank (fun ω => accepted γ ε o ω (L:=L)) :=
  ⟨fun j => Measurable.ite (measurable_regular ε o j) (term_continuous γ o j).measurable measurable_const,
    fun j S => MeasurableSet.const ({j} = S)⟩

theorem generator_bank (γ ε : ℝ) (o : ℤ) (L : ℕ) :
    ClearDiagonalField.MeasurableBank (fun ω => generator γ ε o ω (L:=L)) := by
  refine ⟨?_,fun j S => MeasurableSet.const (ball j 1 = S)⟩
  intro j
  apply Measurable.ite (measurable_regular ε o j) _ measurable_const
  apply Measurable.of_eval
  intro s
  apply Measurable.of_eval
  intro u
  have me (s : Config L) : Measurable (fun ω : Sample => bareEnergy ω o s) := by
    unfold bareEnergy field bond
    fun_prop
  have term := (measurable_pi_apply u).comp ((measurable_pi_apply s).comp (term_continuous γ o j).measurable)
  exact (Complex.measurable_ofReal.comp (((me s).sub (me u)).inv)).mul term

theorem generator_skew (γ ε : ℝ) (o : ℤ) (ω : Sample) (L : ℕ) :
    star (generator γ ε o ω (L:=L)).total = -(generator γ ε o ω (L:=L)).total := by
  simp only [Interaction.total,star_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ regularSites L o ε ω
  · simpa only [generator,hj,ite_true] using swGenerator_skew (bareEnergy ω o) (flipTerm_isHermitian γ ω o j)
  · simp [generator,hj]

def bulkFrame (γ ε : ℝ) (o : ℤ) (ω : Sample) : Frame L :=
  ClearSweep.frame (generator γ ε o ω) (generator_skew γ ε o ω L)

def repairFrame (γ ε : ℝ) (o : ℤ) (ω : Sample) : Frame L :=
  ((isolated (firstBad ε o L ω)).toList.map (bareGate γ o ω)).prod

def physicalFrame (γ ε : ℝ) (o : ℤ) (ω : Sample) : Frame L :=
  repairFrame γ ε o ω * bulkFrame γ ε o ω

def physicalEnergy (γ ε : ℝ) (o : ℤ) (ω : Sample) (s : Config L) : ℝ :=
  (inEigenbasis (physicalFrame γ ε o ω) (boxHam γ ω o L) s s).re

theorem bulkFrame_measurable (γ ε : ℝ) (o : ℤ) (L : ℕ) :
    Measurable (fun ω => bulkFrame γ ε o ω (L:=L)) := by
  apply Measurable.subtype_mk
  let : NormedAlgebra ℚ (Op L) := NormedAlgebra.restrictScalars ℚ ℂ (Op L)
  exact exp_continuous.measurable.comp (generator_bank γ ε o L).total

theorem measurable_firstBad_fiber (ε : ℝ) (o : ℤ) (B : Finset (Fin L)) :
    MeasurableSet {ω : Sample | firstBad ε o L ω = B} := by
  have eq : {ω : Sample | firstBad ε o L ω = B} =
      ⋂ j : Fin L, {ω | j ∈ firstBad ε o L ω ↔ j ∈ B} := by ext; simp [Finset.ext_iff]
  rw [eq]
  apply MeasurableSet.iInter
  intro j
  simp only [mem_firstBad]
  by_cases hj : j ∈ B
  · simpa [hj] using measurable_site_resonant ε (o+(j.val:ℤ))
  · simp only [hj,iff_false]
    exact (measurable_site_resonant ε (o+(j.val:ℤ))).compl

theorem repairFrame_measurable (γ ε : ℝ) (o : ℤ) (L : ℕ) :
    Measurable (fun ω => repairFrame γ ε o ω (L:=L)) := by
  classical
  have fixed (l : List (Fin L)) : Measurable (fun ω : Sample => (l.map (bareGate γ o ω)).prod) := by
    induction l with
    | nil => exact measurable_const
    | cons j l ih => exact (bareGate_measurable γ o j).mul ih
  intro T hT
  have eq : (fun ω : Sample => repairFrame γ ε o ω (L:=L)) ⁻¹' T =
      ⋃ B : Finset (Fin L), {ω | firstBad ε o L ω = B} ∩
        (fun ω => ((isolated B).toList.map (bareGate γ o ω)).prod) ⁻¹' T := by
    ext ω
    simp [repairFrame]
  rw [eq]
  exact MeasurableSet.iUnion fun B => (measurable_firstBad_fiber ε o B).inter (fixed _ hT)

theorem physicalFrame_measurable (γ ε : ℝ) (o : ℤ) (L : ℕ) :
    Measurable (fun ω => physicalFrame γ ε o ω (L:=L)) :=
  (repairFrame_measurable γ ε o L).mul (bulkFrame_measurable γ ε o L)

theorem physicalMatrix_measurable (γ ε : ℝ) (o : ℤ) (L : ℕ) :
    Measurable (fun ω => inEigenbasis (physicalFrame γ ε o ω) (boxHam γ ω o L)) := by
  have U := measurable_subtype_coe.comp (physicalFrame_measurable γ ε o L)
  have h : Continuous (fun ω : Sample => boxHam γ ω o L) :=
    (bareDiagonal_continuous o L).add (continuous_finsetSum _ fun j _ => term_continuous γ o j)
  exact (U.mul h.measurable).mul (continuous_star.measurable.comp U)

theorem physicalEnergy_measurable (γ ε : ℝ) (o : ℤ) (s : Config L) :
    Measurable (fun ω => physicalEnergy γ ε o ω s) := by
  have ev : Continuous (fun M : Op L => (M s s).re) := by fun_prop
  exact ev.measurable.comp (physicalMatrix_measurable γ ε o L)

end ImbrieModel.Multiscale.FirstField
