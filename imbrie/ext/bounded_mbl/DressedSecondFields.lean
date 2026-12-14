import imbrie.ext.bounded_mbl.PhysicalDressedSecond
import imbrie.ext.bounded_mbl.DressedIslandResponse

/-! # Single-field variation of the installed quadratic diagonal -/

open MBL Matrix MeasureTheory MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale Interaction
variable {L : ℕ}

/-- The first commutator has one marked generator when its source mask is fixed. -/
theorem sweepQuadratic_secant {J Δ g : ℝ} (hg : 0<g) (small : 1056*|J|≤g) (i : Fin L)
    (ω : Disorder) (x y : ℝ)
    (mask : failedMask J Δ g L (Function.update ω i.val x)=failedMask J Δ g L (Function.update ω i.val y)) :
    let u := fun z => Function.update ω i.val z
    ‖(sweepQuadratic (L := L) J Δ g (u x)).total-(sweepQuadratic J Δ g (u y)).total‖ ≤
      ((2/(g/8))*(6*Real.exp (4*3))*(Real.exp 1*generatorCost 1 g))*|J|^2*|x-y| := by
  intro u
  let A := fun z => fieldGenerator (L := L) J Δ g (u z)
  let V := hopping J L
  let K := failedSource J (failedMask J Δ g L (u x))
  let b := 6*Real.exp (4*3)*|J|
  let t := |x-y| *2/(g/8)
  let a := generatorCost J g
  have ha : 0≤a := by dsimp [a,generatorCost]; positivity
  have hb : 0≤b := by dsimp [b]; positivity
  have ht : 0≤t := by dsimp [t]; positivity
  obtain ⟨dif,off⟩ := fieldGenerator_response hg small i ω x y mask
  have mark (W : Interaction L (Fin L)) (wb : W.Bounded 4 b) :
      ‖((A x).bracket W).total-((A y).bracket W).total‖ ≤ t*b*(Real.exp 1*a) := by
    have m := marked_coefficient_le (A x) (A y) W (fieldGenerator_same_region ..)
      (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)<4) ha hb ht
      (fieldGenerator_bound hg small _) (fieldGenerator_bound hg small _) dif wb i off 1
    rw [total,total,← Finset.sum_sub_distrib]
    apply (norm_sum_le ..).trans
    rw [show wordFintype (ι := Fin L) (κ := Fin L) 1 = (inferInstance : Fintype (Fin L × Fin L)) from Subsingleton.elim ..] at m
    have scale : 4*Real.exp 1*a/4=Real.exp 1*a := by ring
    simp only [difference,weight,nested,zero_mul,Real.exp_zero,one_mul,Nat.factorial_one,Nat.cast_one,div_one,sub_zero,pow_one,scale] at m
    convert m using 2
    all_goals rfl
  have hv : V.Bounded 4 b := hopping_bounded J L (by norm_num)
  have hv' := mark V hv
  have hk' := mark K (bounded_select _ hv)
  have half (z : ℝ) : (sweepQuadratic (L := L) J Δ g (u z)).total=
      (2:ℂ)⁻¹ • ((A z).bracket V).total+
      (2:ℂ)⁻¹ • ((A z).bracket (failedSource J (failedMask J Δ g L (u z)))).total := by
    rw [sweepQuadratic_total,scaled_total,scaled_total]
    norm_num [elimCoeff,afterZero,Nat.factorial,A,V,one_div]
  rw [half,half,← show failedMask J Δ g L (u x)=failedMask J Δ g L (u y) from mask]
  change ‖_ + (2:ℂ)⁻¹ • ((A x).bracket K).total - (_ + (2:ℂ)⁻¹ • ((A y).bracket K).total)‖ ≤ _
  rw [add_sub_add_comm,← smul_sub,← smul_sub]
  apply (norm_add_le ..).trans
  simp only [norm_smul,norm_inv,Complex.norm_ofNat]
  apply (add_le_add (mul_le_mul_of_nonneg_left hv' (by positivity : 0≤(2:ℝ)⁻¹))
    (mul_le_mul_of_nonneg_left hk' (by positivity : 0≤(2:ℝ)⁻¹))).trans_eq
  dsimp [b,t,a,generatorCost]; rw [abs_one]; ring

/-- Installed energy, expressed through its two local diagonal interactions. -/
def secondInstalledEnergy (J Δ g : ℝ) (ω : Disorder) (s : Config L) :=
  let F := failedMask J Δ g L ω
  ((islandDiagonal F J Δ ω).total s s).re+((secondSource F J Δ g ω).diagPart.total s s).re

private theorem installed_eq (J Δ g : ℝ) (ω : Disorder) (s : Config L) :
    secondInstalledEnergy J Δ g ω s=
      ((islandDiagonal (failedMask J Δ g L ω) J Δ ω).total s s).re+
      (inEigenbasis (dimerFrame (failedMask J Δ g L ω) J Δ ω) (sweepQuadratic J Δ g ω).total s s).re := by
  rw [secondInstalledEnergy,diagPart_total]
  simp only [realDiag,diagonal_apply_eq,Complex.ofReal_re]
  have h : (secondSource (failedMask J Δ g L ω) J Δ g ω).total =
      inEigenbasis (dimerFrame (failedMask J Δ g L ω) J Δ ω) (sweepQuadratic J Δ g ω).total :=
    islandTransport_total (islandPartition _) (islandFrame_spec _ J Δ ω).2.1 (sweepQuadratic J Δ g ω) 4 (dimer_lengths _)
  rw [h]

theorem second_fields {g : ℝ} (hg : 0<g) :
    ∃ j : ℝ, 0<j ∧ ∀ J Δ : ℝ, |J|≤j → ∀ L (H : Disorder → Hulls L),
      (∀ ω, firstFootprints (failedMask J Δ g L ω)⊆H ω) →
      (∀ i, MeasurableSet {ω | ∀ I∈H ω, ¬NearHull i I}) →
      FieldIncrement H (fun ω s => ((boxHam 0 Δ ω 0 L) s s).re) (secondInstalledEnergy J Δ g) (1/4) := by
  let c := (2/(g/8))*(6*Real.exp (4*3))*(Real.exp 1*generatorCost 1 g)
  have cp : 0<c := by dsimp [c,generatorCost]; positivity
  refine ⟨min (g/1056) (min 1 (1/(8*c))),lt_min (by positivity) (lt_min zero_lt_one (by positivity)),?_⟩
  intro J Δ sm L H old hm
  have cut : 1056*|J|≤g := by linarith only [sm.trans (min_le_left ..)]
  have sm' := sm.trans (min_le_right ..)
  have one : |J|≤1 := sm'.trans (min_le_left ..)
  have eight := (le_div_iff₀ (show 0<8*c by positivity)).mp (sm'.trans (min_le_right ..))
  have budget : c*|J|^2 ≤ 1/8 := by
    have sq : |J| *|J| ≤ |J| *1 := mul_le_mul_of_nonneg_left one (abs_nonneg _)
    nlinarith only [eight,mul_le_mul_of_nonneg_left sq cp.le]
  let F := failedMask J Δ g L
  let U := fun ω => dimerFrame (F ω) J Δ ω
  have ms : Measurable U := measurable_mask_switch J Δ g (fun m => dimerFrame m J Δ)
    (fun m => islandFrame_measurable _ J Δ)
  refine ⟨?_,hm,?_⟩
  · intro s; simp only [installed_eq]
    apply (island_energy_measurable J Δ g s).add
    apply Complex.measurable_re.comp
    have mx : Measurable fun ω => (sweepQuadratic (L := L) J Δ g ω).total := by
      apply Measurable.of_eval_matrix; intro a b
      simp only [total,Matrix.sum_apply]
      exact Finset.measurable_sum _ fun k _ => sweepQuadratic_measurable J Δ g k a b
    have mg := measurable_subtype_coe.comp ms
    change Measurable fun ω => inEigenbasis (U ω) (sweepQuadratic J Δ g ω).total s s
    simp only [inEigenbasis,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
    apply Finset.measurable_sum; intro k _
    exact (Finset.measurable_sum _ fun l _ => (mg.eval_matrix.mul mx.eval_matrix)).mul
      (Complex.continuous_conj.measurable.comp mg.eval_matrix)
  · intro i s ω x y; dsimp only; intro hx hy
    let u := fun z => Function.update ω i.val z
    have h₁ := fun I h => hx I (old _ h)
    have h₂ := fun I h => hy I (old _ h)
    have fixed : U (u x)=U (u y) := congrArg List.prod (isolated_gate_list_clear J Δ g i ω x y h₁ h₂)
    have island := island_field_secant J Δ g i s ω x y h₁ h₂
    have mask := failedMask_eq_on_clear J Δ g i ω x y h₁ h₂
    let X := fun z => (sweepQuadratic (L := L) J Δ g (u z)).total
    have b := sweepQuadratic_secant hg cut i ω x y mask
    have sz : ‖X x-X y‖ ≤ c*|J|^2*|x-y| := b
    let op := inEigenbasis (U (u y)) (X x-X y)
    have e := (Complex.abs_re_le_norm (op s s)).trans (entry_le_norm op s s)
    dsimp only [op] at e
    rw [norm_inEigenbasis,inEigenbasis_sub,Matrix.sub_apply,Complex.sub_re] at e
    simp only [installed_eq]
    change |(_+(inEigenbasis (U (u x)) (X x) s s).re-_) - (_+(inEigenbasis (U (u y)) (X y) s s).re-_)|≤_
    rw [fixed]
    dsimp only at island
    rw [show ∀ a b c d e f : ℝ, (a+b-c)-(d+e-f)=(a-c-(d-f))+(b-e) by intros; ring,
      island,sub_self,zero_add]
    exact e.trans (sz.trans ((mul_le_mul_of_nonneg_right budget (abs_nonneg _)).trans_eq (by ring)))

end BoundedMBL
