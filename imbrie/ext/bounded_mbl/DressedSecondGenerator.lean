import imbrie.ext.bounded_mbl.PhysicalDressedSecond
import imbrie.ext.bounded_mbl.DressedIslandResponse

/-! # Explicit generator in the repaired diagonal basis -/

open MBL Matrix MeasureTheory MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale Interaction
variable {L : ℕ}

/-- The off-diagonal part of the quadratic source, restricted to passing boxes. -/
def secondPassingSource (F : Region L) (J Δ g d : ℝ) (ω : Disorder) : Interaction L (Fin L) :=
  open Classical in (secondSource F J Δ g ω).offPart.select (secondPass J Δ d ω 11)

private theorem support_sector {V : Op L} {W : Region L} (hV : MFI.SupportedOn W V)
    (s t : Config L) (ne : (fun k : {j // j ∉ W} => s k) ≠ (fun k : {j // j ∉ W} => t k)) : V s t = 0 := by
  classical
  have hex : ∃ j : {k // k ∉ W}, s j ≠ t j := by
    by_contra! h
    exact ne (funext h)
  obtain ⟨⟨j,hj⟩,hst⟩ := hex
  exact HeavyTail.apply_eq_zero_of_commute_z _ j (hV j hj (pauli 2)).symm s t hst

private theorem secondGenerator_supported (F : Region L) (J Δ g d : ℝ) (ω : Disorder) (j : Fin L) :
    MFI.SupportedOn (ball j 23)
      (swGenerator (islandDiagonal F J Δ ω).energy ((secondPassingSource F J Δ g d ω).term j)) := by
  classical
  let D := islandDiagonal F J Δ ω
  let V := secondPassingSource F J Δ g d ω
  let W := ball j 23
  let U := ball j 11
  let fix (s : Config L) := splice W s 0
  let label (s : Config L) := fun k : {k // k ∉ U} => s k
  have inside : U ⊆ W := ball_subset_ball (by simp)
  have hV : MFI.SupportedOn U (V.term j) := V.supported j
  have loc := D.short_local (islandDiagonal_local F J Δ ω).2.1 j 11 12
  rw [show D.short 12=D from islandDiagonal_short ..] at loc
  change LocalEnergyDifferences D.energy U W at loc
  have eq : swGenerator D.energy (V.term j) = swGenerator (fun s => D.energy (fix s)) (V.term j) := by
    ext s t
    by_cases same : label s = label t
    · have agreement : ∀ i ∉ U, s i=t i := fun i hi => congrFun same ⟨i,hi⟩
      simp only [swGenerator,Matrix.of_apply,fix,loc s t agreement 0]
    · simp [swGenerator,support_sector hV s t same]
  exact eq ▸ swGenerator_frozen_support W D.energy (hV.mono inside)

/-- The canonical generator in the diagonal energy labels. Both its source
and its denominators come from the same repaired physical sample. -/
def secondGenerator (F : Region L) (J Δ g d : ℝ) (ω : Disorder) : Interaction L (Fin L) where
  region j := ball j 23
  term j := swGenerator (islandDiagonal F J Δ ω).energy ((secondPassingSource F J Δ g d ω).term j)
  supported := secondGenerator_supported F J Δ g d ω

theorem secondGenerator_intervals (F : Region L) (J Δ g d : ℝ) (ω : Disorder) :
    (secondGenerator F J Δ g d ω).Intervals := intervals_of_balls id (fun _ => 23) (fun _ => rfl)

private theorem passingSource_hermitian_diag (F : Region L) (J Δ g d : ℝ) (ω : Disorder) (j : Fin L) :
    let V := secondPassingSource F J Δ g d ω
    (V.term j).IsHermitian ∧ (V.term j).diag=0 := by
  classical
  dsimp only [secondPassingSource,select]
  split_ifs
  · let A := (secondSource F J Δ g ω).term j
    have hh : A.IsHermitian := dressedQuadratic_hermitian F J Δ g ω j
    change (A-realDiag A).IsHermitian ∧ (A-realDiag A).diag=0
    constructor
    · apply hh.sub
      apply Matrix.isHermitian_diagonal_of_self_adjoint
      funext s
      simp
    · ext s
      have h := (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr (hh.apply s s)
      change A s s-realDiag A s s=0
      simp only [realDiag,diagonal_apply_eq,sub_eq_zero]
      apply Complex.ext <;> simp [h]
  · simp

theorem secondGenerator_skew (F : Region L) (J Δ g d : ℝ) (ω : Disorder) :
    star (secondGenerator F J Δ g d ω).total = -(secondGenerator F J Δ g d ω).total := by
  simp only [total,star_sum,secondGenerator,swGenerator_skew _ (passingSource_hermitian_diag F J Δ g d ω _).1,
    Finset.sum_neg_distrib]

/-- The explicit generator cancels the passing source term by term, with the
sectorwise operator bound at the dressed gap `d/8`. -/
theorem secondGenerator_local (F : Region L) (J Δ g : ℝ) {d : ℝ} (ω : Disorder)
    (hd : 0<d) (margin : secondComparisonLoss 11 J≤d/8) (j : Fin L) :
    let V := secondPassingSource F J Δ g d ω
    let A := secondGenerator F J Δ g d ω
    let D := islandDiagonal F J Δ ω
    ‖A.term j‖ ≤ (2/(d/8))*‖V.term j‖ ∧ A.term j*D.total-D.total*A.term j = -V.term j := by
  classical
  intro V A D
  let label (s : Config L) := fun k : {k // k ∉ ball j 11} => s k
  have hV : MFI.SupportedOn (ball j 11) (V.term j) := V.supported j
  by_cases pass : secondPass J Δ d ω 11 j
  · have sep (s t : Config L) (ne : s≠t) (same : label s=label t) : d/8 ≤ |D.energy s-D.energy t| := by
      have h := islandDiagonal_gap F J Δ ω j 11 hd pass s t ne (fun k hk => congrFun same ⟨k,hk⟩)
      change d/4-secondComparisonLoss 11 J ≤ _ at h
      linarith only [h,margin]
    have cancel := swGenerator_cancel label D.energy (V.term j) (support_sector hV) (by positivity : 0<d/8) sep
    have diag := (islandDiagonal_local F J Δ ω).1.total_eq
    change D.total=diagonal (fun s => (D.energy s : ℂ)) at diag
    refine ⟨swGenerator_bound label D.energy (V.term j) (support_sector hV) (by positivity : 0<d/8) sep,?_⟩
    rw [diag]
    have off : (V.term j).diag=0 := (passingSource_hermitian_diag F J Δ g d ω j).2
    rw [off,show diagonal (0 : Config L → ℂ) = (0 : Op L) by ext; simp,zero_sub] at cancel
    exact cancel
  · have zero : V.term j=0 := by simp [V,secondPassingSource,select,pass]
    have az : A.term j=0 := by
      change swGenerator D.energy (V.term j)=0
      ext s t
      simp [swGenerator,zero]
    simp [zero,az]

theorem secondGenerator_cancel (F : Region L) (J Δ g : ℝ) {d : ℝ} (ω : Disorder)
    (hd : 0<d) (margin : secondComparisonLoss 11 J≤d/8) :
    let V := secondPassingSource F J Δ g d ω
    let A := secondGenerator F J Δ g d ω
    let D := islandDiagonal F J Δ ω
    A.total*D.total-D.total*A.total = -V.total := by
  intro V A D
  change (∑ j,A.term j)*D.total-D.total*(∑ j,A.term j) = -∑ j,V.term j
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => (secondGenerator_local F J Δ g ω hd margin j).2

theorem secondGenerator_bounded (F : Region L) (J Δ g : ℝ) {d b : ℝ} (ω : Disorder)
    (hd : 0<d) (hb : 0≤b) (margin : secondComparisonLoss 11 J≤d/8)
    (hQ : (secondSource F J Δ g ω).Bounded 3 b) :
    (secondGenerator F J Δ g d ω).Bounded 3 (secondGeneratorCost d b) := by
  classical
  have hv := bounded_select (secondPass J Δ d ω 11) ((secondSource F J Δ g ω).offPart_bound hQ)
  exact bounded_collar (V := secondPassingSource F J Δ g d ω) id (fun _ => 11) 12
    (fun _ => rfl) (fun _ => rfl) (by norm_num) (by positivity) (by positivity)
    hv fun j => (secondGenerator_local F J Δ g ω hd margin j).1

/-- Each transported quadratic source has measurable entries when the first
mask is selected by the physical gap comparisons. -/
theorem secondSource_measurable (J Δ g : ℝ) (j : Fin L) (s t : Config L) :
    Measurable fun ω => (secondSource (failedMask J Δ g L ω) J Δ g ω).term j s t := by
  apply measurable_mask_switch J Δ g (fun F ω => (secondSource F J Δ g ω).term j s t)
  intro F
  let S := dimerFrame F J Δ
  have ms := measurable_subtype_coe.comp (islandFrame_measurable (isolatedDimers F) J Δ)
  change Measurable fun ω => inEigenbasis (S ω) ((sweepQuadratic J Δ g ω).term j) s t
  simp only [inEigenbasis,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  apply Finset.measurable_sum
  intro k _
  exact (Finset.measurable_sum _ fun l _ => ms.eval_matrix.mul (sweepQuadratic_measurable J Δ g j l k)).mul
    (Complex.continuous_conj.measurable.comp ms.eval_matrix)

theorem secondPassingSource_measurable (J Δ g d : ℝ) (j : Fin L) (s t : Config L) :
    Measurable fun ω => (secondPassingSource (failedMask J Δ g L ω) J Δ g d ω).term j s t := by
  classical
  let P := {ω | secondPass J Δ d ω 11 j}
  have hp : MeasurableSet P := by
    have eq : P = {ω | ¬ BoxSep J Δ ω (residualStart j 27) (residualLength j 27) d}ᶜ := by
      ext ω
      change BoxSep J Δ ω (residualStart j 27) (residualLength j 27) d ↔ ¬¬_
      exact not_not.symm
    rw [eq]
    exact (measurable_not_boxSep J Δ d (residualStart j 27) (residualLength j 27)).compl
  let X := fun ω => (secondSource (failedMask J Δ g L ω) J Δ g ω).term j
  have hf : Measurable fun ω => ((secondSource (failedMask J Δ g L ω) J Δ g ω).offPart.term j) s t := by
    change Measurable fun ω => (X ω-realDiag (X ω)) s t
    simp only [Matrix.sub_apply,realDiag]
    apply (secondSource_measurable J Δ g j s t).sub
    by_cases same : s=t
    · subst t
      simp only [Matrix.diagonal_apply_eq]
      exact Complex.measurable_ofReal.comp (Complex.measurable_re.comp (secondSource_measurable J Δ g j s s))
    · simp [Matrix.diagonal_apply_ne _ same]
  have eq : (fun ω => (secondPassingSource (failedMask J Δ g L ω) J Δ g d ω).term j s t) =
      P.piecewise (fun ω => ((secondSource (failedMask J Δ g L ω) J Δ g ω).offPart.term j) s t) (fun _ => 0) := by
    funext ω
    by_cases pass : secondPass J Δ d ω 11 j <;> simp [secondPassingSource,select,Set.piecewise,P,pass]
  rw [eq]
  exact hf.piecewise hp measurable_const

theorem secondGenerator_measurable (J Δ g d : ℝ) (j : Fin L) (s t : Config L) :
    Measurable fun ω => (secondGenerator (failedMask J Δ g L ω) J Δ g d ω).term j s t := by
  have me (u : Config L) : Measurable fun ω =>
      (islandDiagonal (failedMask J Δ g L ω) J Δ ω).energy u := by
    simpa only [energy,total,Matrix.sum_apply,Complex.re_sum] using island_energy_measurable J Δ g u
  simp only [secondGenerator,swGenerator,Matrix.of_apply]
  exact (Complex.measurable_ofReal.comp ((me s).sub (me t)).inv).mul (secondPassingSource_measurable J Δ g d j s t)

end BoundedMBL
