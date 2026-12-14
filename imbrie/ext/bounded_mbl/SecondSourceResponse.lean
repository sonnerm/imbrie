import imbrie.ext.bounded_mbl.DressedSecondGenerator
import imbrie.ext.bounded_mbl.SecondSmallBoxes
import imbrie.ext.bounded_mbl.SecondBoxGeometry

/-! # Marked quadratic source rows in the dimer frame -/

open MBL Matrix MBL.Imbrie MBL.LightCone MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale Interaction
variable {L : ℕ}

def quadraticRowSlope (g : ℝ) :=
  (2/(g/8))*(6*Real.exp (4*3))*(Real.exp 1*generatorCost 1 g)

private def row (A V : Interaction L (Fin L)) (j : Fin L) : Op L :=
  ∑ k, (A.bracket V).term (j,k)

private theorem row_formula (J Δ g : ℝ) (ω : Disorder) (j : Fin L) :
    let A := fieldGenerator J Δ g ω
    (sweepQuadratic J Δ g ω).term j =
      (2:ℂ)⁻¹ • row A (hopping J L) j+
      (2:ℂ)⁻¹ • row A (failedSource J (failedMask J Δ g L ω)) j := by
  intro A
  change (∑ k, ((elimCoeff 1:ℝ):ℂ) • (A.bracket _).term (j,k))+
    (∑ k, ((afterZero 1:ℝ):ℂ) • (A.bracket _).term (j,k))=_
  norm_num [elimCoeff,afterZero,Nat.factorial,row,Finset.smul_sum]

theorem secondSource_rows_secant {J Δ g : ℝ} (hg : 0<g) (cut : 1056*|J|≤g) (i : Fin L)
    (ω : Disorder) (x y : ℝ)
    (hx : ∀ I ∈ firstFootprints (failedMask J Δ g L (Function.update ω i.val x)), ¬NearHull i I)
    (hy : ∀ I ∈ firstFootprints (failedMask J Δ g L (Function.update ω i.val y)), ¬NearHull i I) :
    let u := fun z => Function.update ω i.val z
    let Q := fun z => secondSource (failedMask J Δ g L (u z)) J Δ g (u z)
    (∑ j, ‖(Q x).term j-(Q y).term j‖)≤quadraticRowSlope g*|J|^2*|x-y| ∧
    ∀ j, i∉ball j 5 → (Q x).term j=(Q y).term j := by
  intro u Q
  let A := fun z => fieldGenerator (L := L) J Δ g (u z)
  let V := hopping J L
  let K := failedSource J (failedMask J Δ g L (u x))
  let b := 6*Real.exp (4*3)*|J|
  let t := |x-y| *2/(g/8)
  let a := generatorCost J g
  have ha : 0≤a := by dsimp [a,generatorCost]; positivity
  have hb : 0≤b := by dsimp [b]; positivity
  have ht : 0≤t := by dsimp [t]; positivity
  have mask := failedMask_eq_on_clear J Δ g i ω x y hx hy
  obtain ⟨dif,off⟩ := fieldGenerator_response hg cut i ω x y mask
  have fixed := congrArg List.prod (isolated_gate_list_clear J Δ g i ω x y hx hy)
  let U := fun z => dimerFrame (failedMask J Δ g L (u z)) J Δ (u z)
  change U x=U y at fixed
  have form (j) : (Q x).term j-(Q y).term j=inEigenbasis (U y)
      ((2:ℂ)⁻¹ • (row (A x) V j-row (A y) V j)+(2:ℂ)⁻¹ • (row (A x) K j-row (A y) K j)) := by
    change inEigenbasis (U x) ((sweepQuadratic J Δ g (u x)).term j)-inEigenbasis (U y) ((sweepQuadratic J Δ g (u y)).term j)=_
    rw [fixed,← inEigenbasis_sub,row_formula,row_formula,← show failedMask J Δ g L (u x)=failedMask J Δ g L (u y) from mask,
      add_sub_add_comm,← smul_sub,← smul_sub]
  constructor
  · have mark (W : Interaction L (Fin L)) (wb : W.Bounded 4 b) :
        (∑ j, ‖row (A x) W j-row (A y) W j‖) ≤ t*b*(Real.exp 1*a) := by
      have m := marked_coefficient_le (A x) (A y) W (fieldGenerator_same_region ..)
        (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)<4) ha hb ht
        (fieldGenerator_bound hg cut _) (fieldGenerator_bound hg cut _) dif wb i off 1
      rw [show wordFintype (ι := Fin L) (κ := Fin L) 1 = (inferInstance : Fintype (Fin L × Fin L)) from Subsingleton.elim ..] at m
      have scale : 4*Real.exp 1*a/4=Real.exp 1*a := by ring
      simp only [difference,weight,nested,zero_mul,Real.exp_zero,one_mul,Nat.factorial_one,Nat.cast_one,div_one,sub_zero,pow_one,scale] at m
      have flat : (∑ w : Fin L × Fin L, ‖((A x).bracket W).term w-((A y).bracket W).term w‖) ≤ t*b*(Real.exp 1*a) := by
        convert m using 2 <;> rfl
      rw [Fintype.sum_prod_type] at flat
      apply (Finset.sum_le_sum (fun j _ => ?_)).trans flat
      rw [row,row,← Finset.sum_sub_distrib]; exact norm_sum_le .. 
    have hv := hopping_bounded J L (by norm_num : (0:ℝ)≤4)
    let diff (W : Interaction L (Fin L)) j := ‖row (A x) W j-row (A y) W j‖
    have each (j) : ‖(Q x).term j-(Q y).term j‖ ≤ (2:ℝ)⁻¹*diff V j+(2:ℝ)⁻¹*diff K j := by
      rw [form,norm_inEigenbasis]
      simpa only [norm_smul,norm_inv,Complex.norm_ofNat,diff] using norm_add_le
        ((2:ℂ)⁻¹ • (row (A x) V j-row (A y) V j)) ((2:ℂ)⁻¹ • (row (A x) K j-row (A y) K j))
    apply (Finset.sum_le_sum fun j _ => each j).trans
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    apply (add_le_add (mul_le_mul_of_nonneg_left (mark V hv) (by norm_num : 0≤(2:ℝ)⁻¹))
      (mul_le_mul_of_nonneg_left (mark K (bounded_select _ hv)) (by norm_num : 0≤(2:ℝ)⁻¹))).trans_eq
    dsimp [quadraticRowSlope,b,t,a,generatorCost]; rw [abs_one]; ring
  · intro j hj
    have eq (W : Interaction L (Fin L)) : row (A x) W j=row (A y) W j := by
      simp only [row,bracket]; change (∑ k, ((A x).term j*W.term k-W.term k*(A x).term j))=_
      rw [show (A x).term j=(A y).term j from off j hj]
    apply sub_eq_zero.mp; rw [form,eq V,eq K]; simp [inEigenbasis]

theorem ball_response_le {A B : Interaction L (Fin L)} (r : ℕ)
    (ra : ∀ j, A.region j=ball j r) (rb : ∀ j, B.region j=ball j r) {μ : ℝ} (hμ : 0≤μ) :
    responseMass μ A B ≤ Real.exp (μ*(2*r+1:ℕ))*(∑ j, ‖A.term j-B.term j‖) := by
  let D := difference A B (funext fun k => (ra k).trans (rb k).symm)
  have sum := sum_piece_weight D μ
  simp only [D,piece_difference] at sum
  apply sum.trans; rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j _
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hμ
  change ((A.region j).card:ℝ)≤_; rw [ra]; exact_mod_cast MFI.card_ball_le j r

theorem secondSource_response {J Δ g μ : ℝ} (hg : 0<g) (cut : 1056*|J|≤g) (hμ : 0≤μ)
    (H : Disorder → Hulls L) (old : ∀ ω, firstFootprints (failedMask J Δ g L ω)⊆H ω) :
    RemainderResponse H (fun ω => secondSource (failedMask J Δ g L ω) J Δ g ω) μ
      (2*Real.exp (μ*23)*quadraticRowSlope g*|J|^2) := by
  refine ⟨fun j S => MeasurableSet.const (ball j 11=S),secondSource_measurable J Δ g,?_⟩
  intro i ω x y; dsimp only; intro hx hy
  have slope := (secondSource_rows_secant hg cut i ω x y (fun I h => hx I (old _ h)) (fun I h => hy I (old _ h))).1
  apply (ball_response_le 11 (fun _ => rfl) (fun _ => rfl) hμ).trans
  exact (mul_le_mul_of_nonneg_left slope (Real.exp_pos _).le).trans_eq (by norm_num; ring)

end BoundedMBL
