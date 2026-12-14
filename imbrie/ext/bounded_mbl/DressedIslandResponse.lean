import imbrie.ext.bounded_mbl.DressedIslandForm

/-! # One-field control of the physical dimer repair -/

open MBL Matrix MBL.Imbrie MBL.LightCone MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale Interaction
variable {L : ℕ}

private theorem interaction_ext {ι : Type*} {A B : Interaction L ι} (hr : A.region=B.region)
    (ht : ∀ k,A.term k=B.term k) : A=B := by
  cases A; cases B; congr 1; exact funext ht

theorem measurable_mask_switch {α : Type*} [MeasurableSpace α] (J Δ g : ℝ)
    (f : Region L → Disorder → α) (mf : ∀ F, Measurable (f F)) :
    Measurable fun ω => f (failedMask J Δ g L ω) ω := by
  intro V mv
  have eq : (fun ω => f (failedMask J Δ g L ω) ω) ⁻¹' V =
      ⋃ F : Region L, {ω | failedMask J Δ g L ω=F} ∩ (f F ⁻¹' V) := by ext; simp
  rw [eq]; exact MeasurableSet.iUnion fun F => (measurable_mask_property J Δ g (·=F)).inter (mf F mv)

private theorem dimer_frame_same (J Δ g : ℝ) (i : Fin L) (ω : Disorder) (x y : ℝ)
    (hx : ∀ I ∈ firstFootprints (failedMask J Δ g L (Function.update ω i.val x)), ¬NearHull i I)
    (hy : ∀ I ∈ firstFootprints (failedMask J Δ g L (Function.update ω i.val y)), ¬NearHull i I) :
    let u := fun z => Function.update ω i.val z
    dimerFrame (failedMask J Δ g L (u x)) J Δ (u x)=dimerFrame (failedMask J Δ g L (u y)) J Δ (u y) :=
  congrArg List.prod (isolated_gate_list_clear J Δ g i ω x y hx hy)

private theorem measurable_conj {S : Disorder → Frame L} {X : Disorder → Op L}
    (ms : Measurable S) (mx : ∀ s t, Measurable fun ω => X ω s t) (s t : Config L) :
    Measurable fun ω => inEigenbasis (S ω) (X ω) s t := by
  have mg := measurable_subtype_coe.comp ms
  simp only [inEigenbasis,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  apply Finset.measurable_sum; intro k _
  exact (Finset.measurable_sum _ fun l _ => (mg.eval_matrix.mul (mx l k))).mul
    (Complex.continuous_conj.measurable.comp mg.eval_matrix)

/-- Project out noninterval labels before padding. This also fixes a version
on the exceptional samples of an almost-sure interval estimate. -/
def intervalPieces {ι : Type} [Fintype ι] (A : Interaction L ι) :=
  open Classical in A.bySupport.select fun S => ∀ i∈S, ∀ j∈S, Finset.Icc i j ⊆ S

theorem intervalPieces_eq {ι : Type} [Fintype ι] {A : Interaction L ι} (ints : A.Intervals) :
    intervalPieces A=A.bySupport := by
  apply interaction_ext (A := intervalPieces A) (B := A.bySupport) rfl; intro S
  by_cases z : A.bySupport.term S=0
  · simp [intervalPieces,select,z]
  · have hs : ∀ i∈S, ∀ j∈S, Finset.Icc i j ⊆ S := grouped_intervals ints S z
    change (if (∀ i∈S, ∀ j∈S, Finset.Icc i j ⊆ S) then A.bySupport.term S else 0)=_
    rw [ite_eq_left hs]

def repairedError {ι : Type} [Fintype ι] (J Δ g : ℝ) (R : Disorder → Interaction L ι) (ω : Disorder) :=
  dimerTransport (failedMask J Δ g L ω) J Δ ω (intervalPieces (R ω))

theorem repairedError_response {ι : Type} [Fintype ι] (J Δ g : ℝ) (R : Disorder → Interaction L ι)
    (H : Disorder → Hulls L) (old : ∀ ω, firstFootprints (failedMask J Δ g L ω) ⊆ H ω)
    {q : ℝ} (resp : RemainderResponse H R 1 q) :
    RemainderResponse H (repairedError J Δ g R) 1 (Real.exp 8*q) := by
  classical
  let F := failedMask J Δ g L
  let S := fun ω => dimerFrame (F ω) J Δ ω
  let E := repairedError J Δ g R
  let ok (P : Region L) := ∀ i∈P, ∀ j∈P, Finset.Icc i j ⊆ P
  have term (ω) (P : Region L) : (E ω).term P=inEigenbasis (S ω) (if ok P then (R ω).piece P else 0) := rfl
  have reg (ω) : (E ω).region=pad 4 := rfl
  have ms : Measurable S := measurable_mask_switch J Δ g (fun m => dimerFrame m J Δ)
    (fun m => islandFrame_measurable _ J Δ)
  refine ⟨fun P Q => MeasurableSet.const (pad 4 P=Q),?_,?_⟩
  · intro P s t; simp only [← show E=repairedError J Δ g R from rfl,term]
    apply measurable_conj ms; intro u v
    by_cases hp : ok P
    · simp only [hp,ite_true]; exact resp.bySupport.term_measurable P u v
    · simp [hp,measurable_const]
  · intro i ω x y; dsimp only; intro hx hy
    let u := fun z => Function.update ω i.val z
    have eq : S (u x)=S (u y) := dimer_frame_same J Δ g i ω x y
      (fun I h => hx I (old _ h)) (fun I h => hy I (old _ h))
    let A := E (u x); let B := E (u y)
    have reg' : A.region=B.region := (reg _).trans (reg _).symm
    let D := difference A B reg'
    have sum := sum_piece_weight D 1
    simp only [D,piece_difference] at sum
    apply le_trans sum
    apply le_trans _ ((mul_le_mul_of_nonneg_left (resp.secant i ω x y hx hy) (Real.exp_pos 8).le).trans_eq (by ring))
    unfold responseMass; rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro P _
    change Real.exp (1*((pad 4 P).card:ℝ))*‖(E (u x)).term P-(E (u y)).term P‖ ≤ _
    rw [term,term,eq,← inEigenbasis_sub,norm_inEigenbasis]
    by_cases hp : ok P
    · simp only [hp,ite_true,one_mul]
      rw [← mul_assoc,← Real.exp_add]
      apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (norm_nonneg _)
      exact_mod_cast (by have := pad_card hp 4; omega : (pad 4 P).card≤8+P.card)
    · simp only [hp,ite_false,sub_zero,norm_zero,mul_zero]; positivity

theorem islandReserved_response (J Δ g : ℝ) (H : Disorder → Hulls L)
    (old : ∀ ω, firstFootprints (failedMask J Δ g L ω) ⊆ H ω) :
    RemainderResponse H (fun ω => islandReserved (failedMask J Δ g L ω) J Δ ω) 1 0 := by
  classical
  let F := failedMask J Δ g L
  refine ⟨fun j P => MeasurableSet.const ((reservedPairs J (∅ : Region L)).region j=P),?_,?_⟩
  · intro j s t
    apply measurable_mask_switch J Δ g (fun m ω => (islandReserved m J Δ ω).term j s t)
    intro m
    exact measurable_conj (S := dimerFrame m J Δ) (X := fun _ => (reservedPairs J (m \ isolatedDimers m)).term j)
      (islandFrame_measurable (isolatedDimers m) J Δ) (fun _ _ => measurable_const) s t
  · intro i ω x y; dsimp only; intro hx hy
    let u := fun z => Function.update ω i.val z
    have h₁ := fun I h => hx I (old (u x) h)
    have h₂ := fun I h => hy I (old (u y) h)
    have mask : F (u x)=F (u y) := failedMask_eq_on_clear J Δ g i ω x y h₁ h₂
    have eq := dimer_frame_same J Δ g i ω x y h₁ h₂
    have same : islandReserved (F (u x)) J Δ (u x)=islandReserved (F (u y)) J Δ (u y) := by
      let A := islandReserved (F (u x)) J Δ (u x)
      let B := islandReserved (F (u y)) J Δ (u y)
      have hr : A.region=B.region := (show A.region=(reservedPairs J (∅ : Region L)).region from rfl).trans
        (show (reservedPairs J (∅ : Region L)).region=B.region from rfl)
      apply interaction_ext (A := A) (B := B) hr; intro j
      exact congrArg₂ inEigenbasis eq (congrArg (fun m : Region L => (reservedPairs J (m \ isolatedDimers m)).term j) mask)
    change responseMass 1 (islandReserved (F (u x)) J Δ (u x)) (islandReserved (F (u y)) J Δ (u y)) ≤ _
    rw [same]; simp [responseMass]

/-- The installed island-energy correction is constant along every clear
one-field secant, including for the spectator-controlled unitary. -/
theorem island_field_secant (J Δ g : ℝ) (i : Fin L) (s : Config L) (ω : Disorder) (x y : ℝ)
    (hx : ∀ I ∈ firstFootprints (failedMask J Δ g L (Function.update ω i.val x)), ¬NearHull i I)
    (hy : ∀ I ∈ firstFootprints (failedMask J Δ g L (Function.update ω i.val y)), ¬NearHull i I) :
    let u := fun z => Function.update ω i.val z
    let corr := fun z => ((islandDiagonal (failedMask J Δ g L (u z)) J Δ (u z)).total s s).re-
      ((boxHam 0 Δ (u z) 0 L) s s).re
    corr x=corr y := by
  classical
  intro u corr
  let F := failedMask J Δ g L (u x)
  let T := isolatedDimers F
  let S := dimerFrame F J Δ (u x)
  have mask := failedMask_eq_on_clear J Δ g i ω x y hx hy
  have eq := dimer_frame_same J Δ g i ω x y hx hy
  have out : i∉mobileSites T := by
    intro h; obtain ⟨j,hj,_,hit⟩ := (Finset.mem_filter.mp h).2
    have paid : ball j 6 ∈ firstFootprints F := Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨j,(Finset.mem_filter.mp hj).1,rfl⟩)
    apply hx _ paid
    refine ⟨i,?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_add_right ..,Nat.le_add_right ..⟩⟩
    rcases hit with rfl|hit <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,by omega⟩
  have comm := HeavyTail.commute_z_of_apply S.val i (fun a b ne => (islandFrame_spec T J Δ (u x)).2.2 a b ⟨i,out,ne⟩)
  let X := boxHam 0 Δ (u x) 0 L-boxHam 0 Δ (u y) 0 L
  have diff : X=((x:ℂ)-(y:ℂ)) • siteOp i (pauli 2) := by
    unfold X boxHam chainHam
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · simp only [zero_add,u,Function.update_self,add_sub_add_right_eq_sub,← sub_smul]
    · intro j _ ne
      have val : j.val≠i.val := fun e => ne (Fin.ext e)
      simp [u,Function.update_of_ne val]
    · simp
  have fixed : inEigenbasis S X=X := by
    have h : Commute S.val X := diff ▸ comm.smul_right _
    rw [inEigenbasis,h.eq,Matrix.mul_assoc,show S.val*star S.val=1 from Unitary.coe_mul_star_self S,mul_one]
  have op : inEigenbasis S (partialHam J Δ (u x) 0 T)-inEigenbasis S (partialHam J Δ (u y) 0 T)=X := by
    rw [← inEigenbasis_sub,partialHam,partialHam,add_sub_add_right_eq_sub]; exact fixed
  have h := congrArg (fun M : Op L => (M s s).re) op
  simp only [X,Matrix.sub_apply,Complex.sub_re] at h
  dsimp only [corr]; rw [islandDiagonal_total,islandDiagonal_total,← eq,← mask]
  linarith only [h]

theorem island_energy_measurable (J Δ g : ℝ) (s : Config L) :
    Measurable fun ω => ((islandDiagonal (failedMask J Δ g L ω) J Δ ω).total s s).re := by
  apply measurable_mask_switch J Δ g (fun m ω => ((islandDiagonal m J Δ ω).total s s).re)
  intro m; simp only [islandDiagonal_total]
  apply Complex.measurable_re.comp
  apply measurable_conj (islandFrame_measurable _ J Δ)
  intro a b; simp only [partialHam,Matrix.add_apply]
  exact (measurable_sweep_entry (fun _ => id) (fun _ => 0) 0 Δ 0 0 a b).add measurable_const

end BoundedMBL
