import imbrie.ext.bounded_mbl.DressedSecondGenerator
import imbrie.ext.bounded_mbl.SecondSmallBoxes
import imbrie.ext.bounded_mbl.SecondBoxGeometry

/-! # Resampling the physical inputs to the second rotation -/

open MBL Matrix MBL.Imbrie MBL.LightCone MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale Interaction
variable {L : ℕ}

private theorem dimer_conj_meas (J Δ g : ℝ) (X : Disorder → Op L)
    (mx : ∀ s t, Measurable fun ω => X ω s t) (s t : Config L) :
    Measurable fun ω => inEigenbasis (dimerFrame (failedMask J Δ g L ω) J Δ ω) (X ω) s t := by
  have ms := measurable_subtype_coe.comp (measurable_mask_switch (L := L) J Δ g (fun m => dimerFrame m J Δ)
    (fun m => islandFrame_measurable _ J Δ))
  simp only [inEigenbasis,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  apply Finset.measurable_sum; intro k _
  exact (Finset.measurable_sum _ fun l _ => ms.eval_matrix.mul (mx l k)).mul
    (Complex.continuous_conj.measurable.comp ms.eval_matrix)

set_option maxHeartbeats 1000000 in
private theorem transported_tail_response {J Δ g : ℝ} (hg : 0<g) (cut : 1056*|J|≤g)
    (hc : 4*Real.exp 1*generatorCost J g/(4-2)<1)
    (H : Disorder → Hulls L) (old : ∀ ω, firstFootprints (failedMask J Δ g L ω)⊆H ω)
    (W : Disorder → Interaction L (Fin L)) (c : ℕ → ℝ)
    (co : ∀ n, 0≤c n ∧ c n≤(n.factorial:ℝ)⁻¹)
    (reg : ∀ ω, (W ω).region=(W 0).region) (wm : ∀ j s t, Measurable fun ω => (W ω).term j s t)
    (wf : ∀ ω, (W ω).Bounded 4 (6*Real.exp (4*3)*|J|))
    (ints : ∀ ω, (W ω).Intervals) (ne : ∀ ω j, ((W ω).region j).Nonempty)
    (stable : ∀ ω ω', failedMask J Δ g L ω=failedMask J Δ g L ω' → W ω=W ω') :
    let q := 4*Real.exp 1*generatorCost J g/(4-2)
    let T := fun ω => lieTail (fieldGenerator J Δ g ω) (W ω) (fromTwo c)
    RemainderResponse H (fun ω => dimerTransport (failedMask J Δ g L ω) J Δ ω (T ω)) 2
      (Real.exp 16*(4/(g/8))*(6*Real.exp (4*3)*|J|)*(q/(1-q)^2)) := by
  intro q T
  let A := fieldGenerator (L := L) J Δ g
  let E := fun ω => dimerTransport (failedMask J Δ g L ω) J Δ ω (T ω)
  let U := fun ω => dimerFrame (failedMask J Δ g L ω) J Δ ω
  let b := 6*Real.exp (4*3)*|J|
  have ha : 0≤generatorCost J g := by unfold generatorCost; positivity
  have hb : 0≤b := by dsimp [b]; positivity
  have cc := fromTwo_bounds co
  have cert (ω) := lieTail_cert_two (A ω) (W ω) (fromTwo c) (by simp [fromTwo]) (by simp [fromTwo]) cc
    (ne ω) (intervals_of_balls id (fun _ => 5) (fun _ => rfl)) (ints ω) (by norm_num : (0:ℝ)≤2)
    (by norm_num : (2:ℝ)<4) ha hb (fieldGenerator_bound hg cut ω) (wf ω) hc
  have tm := lieTail_measurable A W (fromTwo c) (fun ω => fieldGenerator_same_region J Δ g ω 0)
    reg (fieldGenerator_measurable J Δ g) wm (fun ω => (cert ω).2.2.2)
  refine ⟨fun j S => MeasurableSet.const (pad 4 j=S),fun S s t => dimer_conj_meas J Δ g _ (tm S) s t,?_⟩
  intro i ω x y; dsimp only; intro hx hy
  let u := fun z => Function.update ω i.val z
  have h₁ := fun I h => hx I (old (u x) h)
  have h₂ := fun I h => hy I (old (u y) h)
  have fixed : U (u x)=U (u y) := congrArg List.prod (isolated_gate_list_clear J Δ g i ω x y h₁ h₂)
  have mask := failedMask_eq_on_clear J Δ g i ω x y h₁ h₂
  have src := (stable _ _ mask).symm
  obtain ⟨dif,off⟩ := fieldGenerator_response hg cut i ω x y mask
  have sy := (cert (u y)).2.2.2
  rw [src] at sy
  have resp := marked_series_le (A (u x)) (A (u y)) (W (u x)) (fieldGenerator_same_region J Δ g _ _)
    (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)<4) ha hb (by positivity)
    (fieldGenerator_bound hg cut _) (fieldGenerator_bound hg cut _) dif (wf _) i off (fromTwo c)
    (fun n => by simpa [abs_of_nonneg (cc n).1] using (cc n).2) (cert (u x)).2.2.2 sy hc
  have pre : (∑ S,Real.exp (2*S.card)*‖(T (u x)).term S-(T (u y)).term S‖)≤
      (|x-y| *2/(g/8)*b)*(q/(1-q)^2) := by
    dsimp only [T]; rw [src]; exact resp
  have regE (z) : (E (u z)).region=pad 4 := rfl
  let D := difference (E (u x)) (E (u y)) ((regE x).trans (regE y).symm)
  have sum := sum_piece_weight D 2
  simp only [D,piece_difference] at sum
  apply sum.trans
  apply le_trans _ ((mul_le_mul_of_nonneg_left pre (Real.exp_pos 16).le).trans_eq (by dsimp [b]; ring))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro S _
  change Real.exp (2*(pad 4 S).card)*‖inEigenbasis (U (u x)) ((T (u x)).term S)-
    inEigenbasis (U (u y)) ((T (u y)).term S)‖ ≤ _
  rw [fixed,← inEigenbasis_sub,norm_inEigenbasis,← mul_assoc,← Real.exp_add]
  by_cases h : ∀ a∈S, ∀ b∈S, Finset.Icc a b⊆S
  · apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (norm_nonneg _)
    have size := pad_card h 4
    exact_mod_cast (by omega : 2*(pad 4 S).card≤16+2*S.card)
  · have zero (z) : (T (u z)).term S=0 := by
      by_contra nz; exact h ((cert (u z)).1 S nz)
    simp [zero]

set_option maxHeartbeats 1000000 in
theorem secondCubic_response {J Δ g : ℝ} (hg : 0<g) (cut : 1056*|J|≤g)
    (hc : 4*Real.exp 1*generatorCost J g/(4-2)<1)
    (H : Disorder → Hulls L) (old : ∀ ω, firstFootprints (failedMask J Δ g L ω)⊆H ω) :
    let q := 4*Real.exp 1*generatorCost J g/(4-2)
    RemainderResponse H (fun ω => dimerTransport (failedMask J Δ g L ω) J Δ ω (sweepCubic J Δ g ω)) 2
      (2*(Real.exp 16*(4/(g/8))*(6*Real.exp (4*3)*|J|)*(q/(1-q)^2))) := by
  intro q
  let V := hopping J L
  let K := fun ω => failedSource J (failedMask J Δ g L ω)
  have hv := hopping_bounded J L (by norm_num : (0:ℝ)≤4)
  have vi : V.Intervals := intervals_of_balls id (fun _ => 1) (fun _ => rfl)
  have vn (j : Fin L) : (V.region j).Nonempty := ⟨j,by simp [V,hopping,ball]⟩
  have one := transported_tail_response hg cut hc H old (fun _ => V) elimCoeff elimCoeff_bounds
    (fun _ => rfl) (fun _ _ _ => measurable_const) (fun _ => hv) (fun _ => vi) (fun _ => vn) (fun _ _ _ => rfl)
  have kr (ω) : (K ω).region=V.region := rfl
  have two := transported_tail_response hg cut hc H old K afterZero afterZero_bounds
    (fun ω => (kr ω).trans (kr 0).symm) (fun j s t T _ => measurable_mask_property J Δ g (fun F => (failedSource J F).term j s t∈T))
    (fun _ => bounded_select _ hv) (fun _ => intervals_select vi _) (fun _ => vn) (fun _ _ eq => congrArg (failedSource J) eq)
  let k := Real.exp 16*(4/(g/8))*(6*Real.exp (4*3)*|J|)*(q/(1-q)^2)
  have both := one.append two (show k+k≤2*k by linarith)
  let a ω := lieTail (fieldGenerator (L := L) J Δ g ω) V (fromTwo elimCoeff)
  let b ω := lieTail (fieldGenerator (L := L) J Δ g ω) (K ω) (fromTwo afterZero)
  let tr := fun (ω : Disorder) (X : Interaction L (Region L)) => dimerTransport (failedMask J Δ g L ω) J Δ ω X
  have eq (ω) : dimerTransport (failedMask J Δ g L ω) J Δ ω (sweepCubic J Δ g ω)=(tr ω (a ω)).append (tr ω (b ω)) := by
    have ext {ι : Type} {A B : Interaction L ι} (hr : A.region=B.region) (ht : A.term=B.term) : A=B := by cases A; cases B; congr
    apply ext <;> funext j <;> cases j <;> rfl
  simp_rw [eq]
  exact both

/-- The reserved rows and their labels are unchanged on clear fibers, at every weight. -/
theorem secondReserved_response (J Δ g μ : ℝ) (H : Disorder → Hulls L)
    (old : ∀ ω, firstFootprints (failedMask J Δ g L ω)⊆H ω) :
    RemainderResponse H (fun ω => islandReserved (failedMask J Δ g L ω) J Δ ω) μ 0 := by
  have h := islandReserved_response J Δ g H old
  refine ⟨h.region_measurable,h.term_measurable,?_⟩
  intro i ω x y; dsimp only; intro hx hy
  let u := fun z => Function.update ω i.val z
  let R := fun z => islandReserved (failedMask J Δ g L (u z)) J Δ (u z)
  have zero := h.secant i ω x y hx hy
  rw [zero_mul] at zero ⊢
  have same (S : Region L) : (R x).piece S-(R y).piece S=0 := by
    have term := Finset.single_le_sum (f := fun P : Region L => Real.exp (1*P.card)*‖(R x).piece P-(R y).piece P‖)
      (fun P _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (Finset.mem_univ S)
    have non : ‖(R x).piece S-(R y).piece S‖≤0 := nonpos_of_mul_nonpos_right (term.trans zero) (Real.exp_pos _)
    exact norm_le_zero_iff.mp non
  change (∑ S, Real.exp (μ*S.card)*‖(R x).piece S-(R y).piece S‖)≤0
  simp [same]

theorem secondCubic_response_uniform {g : ℝ} (hg : 0<g) :
    ∃ j C : ℝ, 0<j ∧ 0<C ∧ ∀ J Δ : ℝ, |J|≤j → ∀ L (H : Disorder → Hulls L),
      (∀ ω, firstFootprints (failedMask J Δ g L ω)⊆H ω) →
      RemainderResponse H (fun ω => dimerTransport (failedMask J Δ g L ω) J Δ ω (sweepCubic J Δ g ω)) 2
        (C*|J|^2) := by
  let b := 6*Real.exp (4*3)
  let k := 4*Real.exp 1*generatorCost 1 g/(4-2)
  let c := 2*Real.exp 16*(4/(g/8))*b
  have bp : 0<b := by unfold b; positivity
  have kp : 0<k := by unfold k generatorCost; positivity
  have cp : 0<c := by unfold c; positivity
  refine ⟨min (g/1056) (1/(2*k)),4*c*k,lt_min (by positivity) (by positivity),by positivity,?_⟩
  intro J Δ sm L H old
  have cut : 1056*|J|≤g := by linarith only [sm.trans (min_le_left ..)]
  have q : 4*Real.exp 1*generatorCost J g/(4-2)=k*|J| := by dsimp [k,generatorCost]; rw [abs_one]; ring
  have half : k*|J|≤1/2 := by linarith only [(le_div_iff₀ (show 0<2*k by positivity)).mp (sm.trans (min_le_right ..))]
  have gt : 0<1-k*|J| := by linarith
  apply (secondCubic_response hg cut (by rw [q]; linarith) H old).weaken
  rw [q]
  rw [show 2*(Real.exp 16*(4/(g/8))*(6*Real.exp (4*3)*|J|)*((k*|J|)/(1-k*|J|)^2)) =
    c*k*|J|^2/(1-k*|J|)^2 by dsimp [c,b]; ring]
  rw [div_le_iff₀ (sq_pos_of_pos gt)]
  have den := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) (show (1:ℝ)/2≤1-k*|J| by linarith) 2
  apply le_trans _ (mul_le_mul_of_nonneg_left den (by positivity : 0≤4*c*k*|J|^2))
  exact le_of_eq (by ring)

end BoundedMBL
