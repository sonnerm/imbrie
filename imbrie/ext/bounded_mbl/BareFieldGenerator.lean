import imbrie.ext.bounded_mbl.LieFieldResponse

/-! # A measurable choice of the simultaneous passing generator -/

open MBL Matrix MeasureTheory MBL.Imbrie
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale
variable {L : ℕ}

private theorem bare_local (Δ : ℝ) (ω : Disorder) (j : Fin L) :
    LocalEnergyDifferences (bareEnergy Δ ω 0 L) (ball j 1) (ball j 5) := by
  let D := Interaction.physical 0 Δ ω 0 L
  have eq : (D.short 4).energy = bareEnergy Δ ω 0 L := by
    funext s
    have sz (k : Fin L) : (D.region k).card<4 := (MFI.card_ball_le k 1).trans_lt (by decide)
    change _ = (D.total s s).re
    simp [Interaction.energy,Interaction.short,Interaction.select,sz,Interaction.total,Matrix.sum_apply]
  rw [← eq]
  exact D.short_local (Interaction.intervals_of_balls id (fun _ => 1) (fun _ => rfl)) j 1 4

private theorem small_subset (j : Fin L) : ball j 1 ⊆ ball j 5 := by
  intro k hk; simp [ball] at hk ⊢; omega

private def labels (j : Fin L) (s : Config L) := fun i : {k // k ∉ ball j 1} => s i

private theorem sector (J : ℝ) (j : Fin L) (s t : Config L) (h : labels j s ≠ labels j t) :
    cutBond J 0 j s t=0 := by
  obtain ⟨i,ne⟩ := Function.ne_iff.mp h
  exact HeavyTail.apply_eq_zero_of_commute_z _ i.val (supported_cut j J 0 i.val i.property (pauli 2)).symm s t ne

/-- Radius-five passing tests on the physical chain bound the bare
denominators on every spectator sector. -/
theorem passing_bare_sector_gap {J Δ g : ℝ} (hg : 0<g) (small : 1056*|J|≤g)
    (ω : Disorder) (j : Fin L) (pass : passingCore J Δ ω 0 id (fun _ => 5) (fun _ => g) j)
    (s t : Config L) (ne : s≠t) (same : labels j s=labels j t) :
    g/8 ≤ |bareEnergy Δ ω 0 L s-bareEnergy Δ ω 0 L t| := by
  let V := Interaction.hopping J L
  have form : inEigenbasis (1 : Frame L) (boxHam J Δ ω 0 L) =
      diagonal (fun s => (bareEnergy Δ ω 0 L s : ℂ))+∑ k, V.term k := by
    rw [← boxHam_zero_diagonal]; simpa [inEigenbasis,V,Interaction.hopping] using boxHam_eq_zero_add_hopping (L := L) J Δ ω 0
  have gap := BoxSep.dressed_transition_gap j pass hg (1 : Frame L) (small_subset j) (bare_local Δ ω j)
    (fun X hs => by change MFI.SupportedOn (ball j 5) (star (1 : Op L)*X*1); simpa using hs)
    V.region V.supported form ne (fun i hi => congrFun same ⟨i,hi⟩)
  have touch := Interaction.touching_norm (by norm_num : (0:ℝ)≤0)
    (Interaction.hopping_bounded J L (le_refl (0:ℝ))) (ball j 5)
  have sz : ((ball j 5).card:ℝ)≤11 := by exact_mod_cast MFI.card_ball_le j 5
  simp only [zero_mul,Real.exp_zero,mul_one] at touch
  change g/4-2*(∑ k ∈ Finset.univ.filter (fun k => ¬Disjoint (V.region k) (ball j 5)), ‖V.term k‖) ≤ _ at gap
  change (∑ k ∈ Finset.univ.filter (fun k => ¬Disjoint (V.region k) (ball j 5)), ‖V.term k‖) ≤ _ at touch
  linarith only [gap,touch,mul_le_mul_of_nonneg_right sz (by positivity : 0≤6*|J|),small]

def fieldGenerator (J Δ g : ℝ) (ω : Disorder) : Interaction L (Fin L) where
  region j := ball j 5
  term j := if j ∈ failedMask J Δ g L ω then 0 else swGenerator (bareEnergy Δ ω 0 L) (cutBond J 0 j)
  supported j := by
    split_ifs
    · exact fun _ _ _ => Commute.zero_right _
    let e := bareEnergy Δ ω 0 L
    have eq : swGenerator e (cutBond J 0 j) = swGenerator (fun s => e (splice (ball j 5) s 0)) (cutBond J 0 j) := by
      ext s t
      by_cases h : labels j s=labels j t
      · simp only [swGenerator,Matrix.of_apply,bare_local Δ ω j s t (fun i hi => congrFun h ⟨i,hi⟩) 0,e]
      · simp [swGenerator,sector J j s t h]
    exact eq ▸ swGenerator_frozen_support (ball j 5) e ((supported_cut j J 0).mono (small_subset j))

theorem fieldGenerator_measurable (J Δ g : ℝ) (j : Fin L) (s t : Config L) :
    Measurable fun ω => (fieldGenerator J Δ g ω).term j s t := by
  classical
  have m : Measurable (fun ω => if j∈failedMask J Δ g L ω then (0:ℂ) else
      (((bareEnergy Δ ω 0 L s-bareEnergy Δ ω 0 L t)⁻¹:ℝ):ℂ)*cutBond J 0 j s t) :=
    Measurable.ite (measurable_mask_property J Δ g (fun F => j∈F)) measurable_const
      ((Complex.measurable_ofReal.comp (((measurable_bareEnergy Δ 0 s).sub (measurable_bareEnergy Δ 0 t)).inv)).mul measurable_const)
  convert m using 1; funext ω; by_cases h : j∈failedMask J Δ g L ω <;> simp [fieldGenerator,swGenerator,h]

private theorem pass_of_nonzero {J Δ g : ℝ} {ω : Disorder} {j : Fin L}
    (good : j∉failedMask J Δ g L ω) (nz : cutBond J 0 j ≠ 0) :
    passingCore J Δ ω 0 id (fun _ => 5) (fun _ => g) j := by
  classical
  by_contra bad
  have valid : j.val+1<L := by by_contra no; exact nz (by simp [cutBond,no])
  exact good (Finset.mem_filter.mpr ⟨Finset.mem_univ _,valid,bad⟩)

def generatorCost (J g : ℝ) := ((2/(g/8))*Real.exp (4*8))*((9:ℝ)*(6*Real.exp (4*3)*|J|))

theorem fieldGenerator_bound {J Δ g : ℝ} (hg : 0<g) (small : 1056*|J|≤g) (ω : Disorder) :
    (fieldGenerator (L := L) J Δ g ω).Bounded 4 (generatorCost J g) := by
  let V := Interaction.hopping J L
  unfold generatorCost
  convert Interaction.bounded_collar (V := V) (S := fieldGenerator (L := L) J Δ g ω) (K := 2/(g/8)) id (fun _ => 1) 4 (fun _ => rfl) (fun _ => rfl)
    (by norm_num) (by positivity) (by positivity) (Interaction.hopping_bounded J L (by norm_num : (0:ℝ)≤4)) ?_ using 1 <;> try norm_num
  intro j
  change ‖if j ∈ _ then (0 : Op L) else swGenerator _ (cutBond J 0 j)‖ ≤ (2/(g/8))*‖cutBond J 0 j‖
  split_ifs with bad
  · simp; positivity
  by_cases z : cutBond J 0 j=0
  · simp [z,swGenerator]; rfl
  exact swGenerator_bound (labels j) _ _ (sector J j) (by positivity)
    (passing_bare_sector_gap hg small ω j (pass_of_nonzero bad z))

private theorem generator_term_change {J Δ g : ℝ} (hg : 0<g) (small : 1056*|J|≤g)
    (j i : Fin L) (ω : Disorder) (x y : ℝ)
    (same : failedMask J Δ g L (Function.update ω i.val x) = failedMask J Δ g L (Function.update ω i.val y)) :
    ‖(fieldGenerator J Δ g (Function.update ω i.val x)).term j -
      (fieldGenerator J Δ g (Function.update ω i.val y)).term j‖ ≤
      ((|x-y| *2/(g/8))*(2/(g/8)))*‖cutBond J 0 j‖ := by
  let u := fun z => Function.update ω i.val z
  change failedMask J Δ g L (u x)=failedMask J Δ g L (u y) at same
  change ‖(fieldGenerator J Δ g (u x)).term j-(fieldGenerator J Δ g (u y)).term j‖≤_
  by_cases bad : j∈failedMask J Δ g L (u x)
  · have bad' : j∈failedMask J Δ g L (u y) := by rwa [← same]
    simp only [fieldGenerator,ite_eq_left bad,ite_eq_left bad',sub_self,norm_zero]; positivity
  have good' : j∉failedMask J Δ g L (u y) := by rwa [← same]
  simp only [fieldGenerator,ite_eq_right bad,ite_eq_right good']
  by_cases z : cutBond J 0 j=0
  · have zero (e : Config L → ℝ) : swGenerator e (cutBond J 0 j)=0 := by ext s t; simp [swGenerator,z]
    rw [zero,zero,z,sub_self,norm_zero,mul_zero]
  exact swGenerator_difference (labels j) _ _ _ (sector J j) (by positivity) (by positivity) (by positivity)
    (passing_bare_sector_gap hg small _ j (pass_of_nonzero bad z))
    (passing_bare_sector_gap hg small _ j (pass_of_nonzero good' z))
    (fun s t _ => by simpa [u] using bare_gap_field_bound Δ 0 i s t ω x y)

private theorem generator_term_far (J Δ g : ℝ) (i j : Fin L) (ω : Disorder) (x y : ℝ)
    (same : failedMask J Δ g L (Function.update ω i.val x) = failedMask J Δ g L (Function.update ω i.val y))
    (far : i∉ball j 5) :
    (fieldGenerator J Δ g (Function.update ω i.val x)).term j=(fieldGenerator J Δ g (Function.update ω i.val y)).term j := by
  simp only [fieldGenerator,same]
  split_ifs
  · rfl
  ext s t
  simp only [swGenerator,Matrix.of_apply]
  by_cases eq : s i=t i
  · have b₁ := bareEnergy_field_secant Δ 0 i s ω x y
    have b₂ := bareEnergy_field_secant Δ 0 i t ω x y
    simp only [zero_add,eq] at b₁ b₂
    rw [show bareEnergy Δ (Function.update ω i.val x) 0 L s-bareEnergy Δ (Function.update ω i.val x) 0 L t =
        bareEnergy Δ (Function.update ω i.val y) 0 L s-bareEnergy Δ (Function.update ω i.val y) 0 L t by linarith]
  · have z := HeavyTail.apply_eq_zero_of_commute_z _ i
        (supported_cut j J 0 i (fun hi => far (small_subset j hi)) (pauli 2)).symm s t eq
    simp [z]

private theorem collar_assembly (D : Interaction L (Fin L)) (J g t : ℝ) (hg : 0<g) (ht : 0≤t)
    (reg : ∀ j, D.region j=ball j 5)
    (amp : ∀ j, ‖D.term j‖≤(t*(2/(g/8)))*‖cutBond J 0 j‖) :
    D.Bounded 4 (t*generatorCost J g) := by
  have h := Interaction.bounded_collar (V := Interaction.hopping J L) (S := D)
    id (fun _ => 1) 4 (fun _ => rfl) reg (by norm_num : (0:ℝ)≤4)
    (by positivity) (show 0≤t*(2/(g/8)) by positivity) (Interaction.hopping_bounded J L (by norm_num)) amp
  intro i
  exact (h i).trans_eq (by norm_num [generatorCost,mul_assoc])

private theorem fieldGenerator_region (J Δ g : ℝ) (ω : Disorder) :
    (fieldGenerator (L := L) J Δ g ω).region=(fun j => ball j 5) := rfl

theorem fieldGenerator_same_region (J Δ g : ℝ) (ω ω' : Disorder) :
    (fieldGenerator (L := L) J Δ g ω).region=(fieldGenerator (L := L) J Δ g ω').region :=
  (fieldGenerator_region J Δ g ω).trans (fieldGenerator_region J Δ g ω').symm

private theorem delta_bond_bound (A B : Interaction L (Fin L)) (ab : A.region=B.region)
    (J g t : ℝ) (hg : 0<g) (ht : 0≤t) (reg : A.region=fun j => ball j 5)
    (amp : ∀ j, ‖A.term j-B.term j‖≤(t*(2/(g/8)))*‖cutBond J 0 j‖) :
    (Interaction.difference A B ab).Bounded 4 (t*generatorCost J g) :=
  collar_assembly _ J g t hg ht (congrFun reg) amp

/-- Only generator windows that contain the changed field can vary on a
fixed mask. The weighted cost is proportional to |J| |x-y|/g². -/
theorem fieldGenerator_response {J Δ g : ℝ} (hg : 0<g) (small : 1056*|J|≤g) (i : Fin L)
    (ω : Disorder) (x y : ℝ)
    (same : failedMask J Δ g L (Function.update ω i.val x) = failedMask J Δ g L (Function.update ω i.val y)) :
    let ux := Function.update ω i.val x
    let uy := Function.update ω i.val y
    (Interaction.difference (fieldGenerator (L := L) J Δ g ux) (fieldGenerator (L := L) J Δ g uy)
      (fieldGenerator_same_region J Δ g ux uy)).Bounded 4 ((|x-y| *2/(g/8))*generatorCost J g) ∧
    ∀ j : Fin L, i∉ball j 5 → (fieldGenerator (L := L) J Δ g ux).term j=(fieldGenerator (L := L) J Δ g uy).term j := by
  intro ux uy
  exact ⟨delta_bond_bound (fieldGenerator (L := L) J Δ g ux) (fieldGenerator (L := L) J Δ g uy)
    (fieldGenerator_same_region J Δ g ux uy) J g (|x-y| *2/(g/8)) hg (by positivity)
    (fieldGenerator_region J Δ g ux) (fun j => generator_term_change hg small j i ω x y same),
    fun j => generator_term_far J Δ g i j ω x y same⟩

theorem fieldGenerator_skew (J Δ g : ℝ) (ω : Disorder) :
    star (fieldGenerator (L := L) J Δ g ω).total = -(fieldGenerator (L := L) J Δ g ω).total := by
  unfold Interaction.total
  rw [star_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro j _
  by_cases fail : j∈failedMask J Δ g L ω
  · simp [fieldGenerator,fail]
  · simpa only [fieldGenerator,ite_eq_right fail] using swGenerator_skew (bareEnergy Δ ω 0 L) (cutBond_isHermitian J 0 j)

def failedSource (J : ℝ) (F : Region L) := (Interaction.hopping J L).select fun j => j∈F

theorem fieldGenerator_cancel {J Δ g : ℝ} (hg : 0<g) (small : 1056*|J|≤g) (ω : Disorder) :
    let A := fieldGenerator (L := L) J Δ g ω
    let D := boxHam 0 Δ ω 0 L
    A.total*D-D*A.total+(Interaction.hopping J L).total =
      (failedSource J (failedMask J Δ g L ω)).total := by
  classical
  intro A D
  unfold Interaction.total
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  by_cases bad : j∈failedMask J Δ g L ω
  · simp [A,fieldGenerator,failedSource,Interaction.select,bad]
  · by_cases z : cutBond J 0 j=0
    · have gen : (A.term j)=0 := by ext s t; simp [A,fieldGenerator,bad,swGenerator,z]
      simp [gen,failedSource,Interaction.select,Interaction.hopping,z,bad]
    · have cancel := swGenerator_cancel (labels j) _ _ (sector J j) (by positivity : 0<g/8)
          (passing_bare_sector_gap hg small ω j (pass_of_nonzero bad z))
      simp only [show (cutBond J 0 j).diag=0 from funext (cutBond_zero_diag J j),
        show diagonal (0 : Config L → ℂ)=0 from diagonal_zero,zero_sub] at cancel
      have diagD : D=diagonal (fun s => (bareEnergy Δ ω 0 L s : ℂ)) := boxHam_zero_diagonal ..
      simp only [A,fieldGenerator,ite_eq_right bad,diagD,failedSource,Interaction.select,Interaction.hopping,cancel,neg_add_cancel]


end BoundedMBL
