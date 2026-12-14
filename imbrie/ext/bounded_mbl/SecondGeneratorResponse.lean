import imbrie.ext.bounded_mbl.DressedSecondGenerator
import imbrie.ext.bounded_mbl.SecondSmallBoxes
import imbrie.ext.bounded_mbl.SecondSourceResponse

/-! # Response of the explicit second generator on clear field fibers -/

open MBL Matrix MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale Interaction
variable {L : ℕ}

def secondGeneratorResponseCost (d b k : ℝ) := (2/(d/8))*(2*k)+(2/(d/8))^2*(2*b)

private theorem same_region (F B : Region L) (J Δ g d : ℝ) (ω η : Disorder) :
    (secondGenerator F J Δ g d ω).region = (secondGenerator B J Δ g d η).region := by
  change (fun j : Fin L => ball j 23) = (fun j : Fin L => ball j 23)
  rfl

private theorem island_energy_secant (J Δ g : ℝ) (i : Fin L) (s : Config L) (ω : Disorder) (x y : ℝ)
    (hx : ∀ I ∈ firstFootprints (failedMask J Δ g L (Function.update ω i.val x)), ¬NearHull i I)
    (hy : ∀ I ∈ firstFootprints (failedMask J Δ g L (Function.update ω i.val y)), ¬NearHull i I) :
    let u := Function.update ω i.val
    let D := fun z => islandDiagonal (failedMask J Δ g L (u z)) J Δ (u z)
    (D x).energy s-(D y).energy s=(x-y)*(Anderson.zsign (s i)).re := by
  intro u D
  have eq := island_field_secant J Δ g i s ω x y hx hy
  have bare := bareEnergy_field_secant Δ 0 i s ω x y
  simp only [bareEnergy,zero_add] at bare
  have diag (z : ℝ) : (D z).energy s=((D z).total s s).re := by
    simp only [energy,total,Matrix.sum_apply,Complex.re_sum]
  rw [diag,diag]
  dsimp only at eq
  linarith only [eq,bare]

private theorem off_norm {X : Op L} : ‖X-realDiag X‖ ≤ 2*‖X‖ :=
  (norm_sub_le _ _).trans (by linarith only [norm_realDiag X])

private theorem off_sub (X Y : Op L) :
    (X-realDiag X)-(Y-realDiag Y)=(X-Y)-realDiag (X-Y) := by
  have eq : realDiag (X-Y)=realDiag X-realDiag Y := by
    simp only [realDiag,Matrix.sub_apply,Complex.sub_re,Complex.ofReal_sub,← diagonal_sub]
  rw [eq]
  abel

private theorem supported_sector {X : Op L} {j : Fin L} (hX : MFI.SupportedOn (ball j 11) X)
    (s t : Config L) (ne : (fun k : {k // k ∉ ball j 11} => s k) ≠ (fun k : {k // k ∉ ball j 11} => t k)) :
    X s t=0 := by
  have point : ∃ k : {k // k ∉ ball j 11}, s k ≠ t k := by
    by_contra! eq
    exact ne (funext eq)
  obtain ⟨⟨k,hk⟩,hn⟩ := point
  exact HeavyTail.apply_eq_zero_of_commute_z _ k (hX k hk (pauli 2)).symm s t hn

private theorem weighted_ball23 (A : Interaction L (Fin L)) (regions : ∀ j, A.region j=ball j 23)
    {c : ℝ} (hc : 0≤c) (terms : ∀ j, ‖A.term j‖≤c) : A.Bounded 3 (47*Real.exp (3*47)*c) := by
  intro i
  let b := Real.exp (3*47)*c
  have fee (j : Fin L) : A.weight 3 j≤b := by
    apply mul_le_mul _ (terms j) (norm_nonneg _) (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [regions]
    exact_mod_cast MFI.card_ball_le j 23
  refine le_trans (Finset.sum_le_sum (g := fun j : Fin L => if j∈ball i 23 then b else 0) fun j _ => ?_) ?_
  · have eq : i∈A.region j ↔ j∈ball i 23 := by simp [regions,ball,and_comm]
    by_cases h : j∈ball i 23
    · simpa only [h,eq.mpr h,ite_true] using fee j
    · have no : i∉A.region j := fun m => h (eq.mp m)
      simp only [no,h,ite_false,le_refl]
  · rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
    have card : ((ball i 23).card:ℝ)≤47 := by exact_mod_cast MFI.card_ball_le i 23
    exact (mul_le_mul_of_nonneg_right card (by dsimp [b]; positivity)).trans_eq (by dsimp [b]; ring)

set_option maxHeartbeats 600000 in
/-- The clear-field response of the generator follows from the termwise
response of the quadratic source. Both gap denominators stay separated on
passing sectors. In a short chain, a rejected comparison has zero source. -/
theorem secondGenerator_response_of_source {J Δ g d b k : ℝ} (hd : 0<d) (hdg : d≤g)
    (margin : secondComparisonLoss 11 J≤d/8) (hb : 0≤b) (hk : 0≤k) (R : ℕ) (hR : 28≤R)
    (i : Fin L) (ω : Disorder) (x y : ℝ)
    (hx : ∀ I ∈ firstFootprints (failedMask J Δ g L (Function.update ω i.val x)), ¬NearHull i I)
    (hy : ∀ I ∈ firstFootprints (failedMask J Δ g L (Function.update ω i.val y)), ¬NearHull i I)
    (cx : ∀ I ∈ secondBoxCores (failedMask J Δ g L (Function.update ω i.val x))
      (secondBoxMask J Δ d L 27 (Function.update ω i.val x)) R, ¬NearHull i I)
    (cy : ∀ I ∈ secondBoxCores (failedMask J Δ g L (Function.update ω i.val y))
      (secondBoxMask J Δ d L 27 (Function.update ω i.val y)) R, ¬NearHull i I) :
    let u := Function.update ω i.val
    let F := failedMask J Δ g L
    let Q := fun z => secondSource (F (u z)) J Δ g (u z)
    let A := fun z => secondGenerator (F (u z)) J Δ g d (u z)
    (∀ j, ‖(Q y).term j‖≤b*|J|^2) →
    (∀ j, ‖(Q x).term j-(Q y).term j‖≤k*|J|^2*|x-y|) →
    (∀ j, i∉ball j 23 → (Q x).term j=(Q y).term j) →
    (difference (A x) (A y) (same_region (F (u x)) (F (u y)) J Δ g d (u x) (u y))).Bounded 3 (47*Real.exp (3*47)*secondGeneratorResponseCost d b k*|J|^2*|x-y|) ∧
    (∀ j, i∉ball j 23 → (A x).term j=(A y).term j) := by
  classical
  intro u F Q A amp diff far
  let D := fun z => islandDiagonal (F (u z)) J Δ (u z)
  let V := fun z => secondPassingSource (F (u z)) J Δ g d (u z)
  let P := fun z => secondPass (L := L) J Δ d (u z) 11
  let gap := d/8
  have gp : 0<gap := by dsimp [gap]; positivity
  have agreed (long : 3≤L) (j : Fin L) : P x j ↔ P y j := by
    have eq := secondBoxMask_eq_on_clear J Δ d 27 R long (by omega) hR F i ω x y cx cy
    have mem : j∈secondBoxMask J Δ d L 27 (u x) ↔ j∈secondBoxMask J Δ d L 27 (u y) := by rw [eq]
    simpa only [secondBoxMask,Finset.mem_filter,Finset.mem_univ,true_and,not_not,P,secondPass] using not_congr mem
  have failedQ (j : Fin L) (z : ℝ) (bad : ¬P z j) (short : L≤2) : (Q z).term j=0 := by
    change inEigenbasis _ ((sweepQuadratic J Δ g (u z)).term j)=0
    rw [small_second_failure_zero hdg short (u z) bad j]
    simp [inEigenbasis]
  have passV (j : Fin L) (z : ℝ) (pass : P z j) : (V z).term j=(Q z).term j-realDiag ((Q z).term j) := by
    simp only [V,secondPassingSource,select,show secondPass J Δ d (u z) 11 j from pass,ite_true]
    rfl
  have failV (j : Fin L) (z : ℝ) (bad : ¬P z j) : (V z).term j=0 := by
    have bad' : ¬secondPass J Δ d (u z) 11 j := bad
    simp [V,secondPassingSource,select,bad']
  have noterm (j : Fin L) (z : ℝ) (bad : ¬P z j) : (A z).term j=0 := by
    change swGenerator (D z).energy ((V z).term j)=0
    ext s t
    simp [swGenerator,failV j z bad]
  have vdiff (j : Fin L) : ‖(V x).term j-(V y).term j‖≤2*(k*|J|^2*|x-y|) := by
    by_cases px : P x j <;> by_cases py : P y j
    · rw [passV _ _ px,passV _ _ py,off_sub]
      exact off_norm.trans (mul_le_mul_of_nonneg_left (diff j) (by norm_num))
    · have short : L≤2 := by by_contra! long; exact py ((agreed long j).mp px)
      rw [passV _ _ px,failV _ _ py,sub_zero]
      have bound := diff j
      rw [failedQ _ _ py short,sub_zero] at bound
      exact off_norm.trans (mul_le_mul_of_nonneg_left bound (by norm_num))
    · have short : L≤2 := by by_contra! long; exact px ((agreed long j).mpr py)
      rw [failV _ _ px,passV _ _ py,zero_sub,norm_neg]
      have bound := diff j
      rw [failedQ _ _ px short,zero_sub,norm_neg] at bound
      exact off_norm.trans (mul_le_mul_of_nonneg_left bound (by norm_num))
    · rw [failV _ _ px,failV _ _ py,sub_self,norm_zero]
      positivity
  have es := fun s => island_energy_secant J Δ g i s ω x y hx hy
  have changeE (s t : Config L) :
      |((D x).energy s-(D x).energy t)-((D y).energy s-(D y).energy t)| ≤ 2*|x-y| := by
    have bare := bare_gap_field_bound Δ 0 i s t ω x y
    have bs := bareEnergy_field_secant Δ 0 i s ω x y
    have bt := bareEnergy_field_secant Δ 0 i t ω x y
    simp only [zero_add] at bs bt
    dsimp only at bare
    simp only [zero_add] at bare
    rw [mul_comm]
    convert bare using 2
    linarith only [es s,es t,bs,bt]
  have sep {j : Fin L} {z : ℝ} (p : P z j) (s t : Config L) (ne : s≠t)
      (agree : ∀ l ∉ ball j 11, s l=t l) : gap ≤ |(D z).energy s-(D z).energy t| := by
    have h := islandDiagonal_gap (F (u z)) J Δ (u z) j 11 hd p s t ne agree
    change d/4-secondComparisonLoss 11 J≤_ at h
    dsimp [gap]
    linarith only [h,margin]
  have ways (j : Fin L) : ‖(A x).term j-(A y).term j‖≤ secondGeneratorResponseCost d b k*|J|^2*|x-y| := by
    let label (s : Config L) := fun l : {l // l ∉ ball j 11} => s l
    have eq_out (s t : Config L) (same : label s=label t) (l : Fin L) (hl : l ∉ ball j 11) : s l=t l :=
      congrFun same ⟨l,hl⟩
    have sup (z : ℝ) : MFI.SupportedOn (ball j 11) ((V z).term j) := (V z).supported j
    by_cases px : P x j <;> by_cases py : P y j
    · let G := fun z => swGenerator (D z).energy
      let T := (V x).term j-(V y).term j
      have supT : MFI.SupportedOn (ball j 11) T := fun l hl Z => (sup x l hl Z).sub_right (sup y l hl Z)
      have splitting : (A x).term j-(A y).term j=G x T+(G x ((V y).term j)-G y ((V y).term j)) := by
        ext s t
        simp only [A,secondGenerator,G,swGenerator,Matrix.sub_apply,Matrix.add_apply,Matrix.of_apply,T,mul_sub]
        abel
      have first := swGenerator_bound label (D x).energy T (supported_sector supT) gp
        (fun s t ne same => sep px s t ne (eq_out s t same))
      have second := swGenerator_difference label (D x).energy (D y).energy ((V y).term j)
        (supported_sector (sup y)) gp gp (show 0≤2*|x-y| by positivity)
        (fun s t ne same => sep px s t ne (eq_out s t same))
        (fun s t ne same => sep py s t ne (eq_out s t same)) (fun s t _ => changeE s t)
      have vy : ‖(V y).term j‖ ≤ 2*(b*|J|^2) := by
        rw [passV _ _ py]
        exact off_norm.trans (mul_le_mul_of_nonneg_left (amp j) (by norm_num))
      rw [splitting]
      apply (norm_add_le _ _).trans
      exact (add_le_add ((first.trans (mul_le_mul_of_nonneg_left (vdiff j) (by positivity))))
        (second.trans (mul_le_mul_of_nonneg_left vy (by positivity)))).trans_eq
        (by dsimp [secondGeneratorResponseCost,gap]; ring)
    · have bound := (secondGenerator_local (F (u x)) J Δ g (u x) hd margin j).1
      have vn := vdiff j
      rw [failV _ _ py,sub_zero] at vn
      rw [noterm _ _ py,sub_zero]
      refine (bound.trans (mul_le_mul_of_nonneg_left vn (by positivity))).trans ?_
      dsimp [secondGeneratorResponseCost]
      nlinarith only [show 0≤(2/(d/8))^2*(2*b)*|J|^2*|x-y| by positivity]
    · have bound := (secondGenerator_local (F (u y)) J Δ g (u y) hd margin j).1
      have vn := vdiff j
      rw [failV _ _ px,zero_sub,norm_neg] at vn
      rw [noterm _ _ px,zero_sub,norm_neg]
      refine (bound.trans (mul_le_mul_of_nonneg_left vn (by positivity))).trans ?_
      dsimp [secondGeneratorResponseCost]
      nlinarith only [show 0≤(2/(d/8))^2*(2*b)*|J|^2*|x-y| by positivity]
    · rw [noterm _ _ px,noterm _ _ py,sub_self,norm_zero]
      unfold secondGeneratorResponseCost
      positivity
  refine ⟨?_,?_⟩
  · have nn : 0≤ secondGeneratorResponseCost d b k*|J|^2*|x-y| := by
      unfold secondGeneratorResponseCost; positivity
    intro l
    have h := weighted_ball23 (difference (A x) (A y) (same_region (F (u x)) (F (u y)) J Δ g d (u x) (u y))) (fun _ => rfl) nn ways l
    exact h.trans_eq (by ring)
  · intro j out
    have long : 3≤L := by by_contra! short; apply out; simp [ball]; omega
    by_cases px : P x j
    · have py := (agreed long j).mp px
      have eqV : (V x).term j=(V y).term j := by rw [passV _ _ px,passV _ _ py,far j out]
      change swGenerator (D x).energy ((V x).term j)=swGenerator (D y).energy ((V y).term j)
      rw [eqV]
      ext s t
      by_cases same : s i=t i
      · have e : (D x).energy s-(D x).energy t=(D y).energy s-(D y).energy t := by
          have bs := es s
          have bt := es t
          rw [same] at bs
          linarith only [bs,bt]
        simp only [swGenerator,Matrix.of_apply,e]
      · have outside : i∉ball j 11 := fun h => out (ball_subset_ball (by simp : Nat.dist j.val j.val+11≤23) h)
        have z := HeavyTail.apply_eq_zero_of_commute_z _ i (((V y).supported j) i outside (pauli 2)).symm s t same
        simp [swGenerator,z]
    · exact (noterm _ _ px).trans (noterm _ _ (fun py => px ((agreed long j).mpr py))).symm

/-- A single volume-independent constant controls the canonical generator
on every clear one-field secant. -/
theorem secondGenerator_response {J Δ g d : ℝ} (hg : 0<g) (hd : 0<d) (hdg : d≤g)
    (cut : 1056*|J|≤g) (margin : secondComparisonLoss 11 J≤d/8) (R : ℕ) (hR : 28≤R)
    (i : Fin L) (ω : Disorder) (x y : ℝ)
    (hx : ∀ I ∈ firstFootprints (failedMask J Δ g L (Function.update ω i.val x)), ¬NearHull i I)
    (hy : ∀ I ∈ firstFootprints (failedMask J Δ g L (Function.update ω i.val y)), ¬NearHull i I)
    (cx : ∀ I ∈ secondBoxCores (failedMask J Δ g L (Function.update ω i.val x))
      (secondBoxMask J Δ d L 27 (Function.update ω i.val x)) R, ¬NearHull i I)
    (cy : ∀ I ∈ secondBoxCores (failedMask J Δ g L (Function.update ω i.val y))
      (secondBoxMask J Δ d L 27 (Function.update ω i.val y)) R, ¬NearHull i I) :
    let u := Function.update ω i.val
    let F := failedMask J Δ g L
    let A := fun z => secondGenerator (F (u z)) J Δ g d (u z)
    let b := generatorCost 1 g*(6*Real.exp (4*3))
    let k := quadraticRowSlope g
    (difference (A x) (A y) (same_region (F (u x)) (F (u y)) J Δ g d (u x) (u y))).Bounded 3 (47*Real.exp (3*47)*secondGeneratorResponseCost d b k*|J|^2*|x-y|) ∧
    (∀ j, i∉ball j 23 → (A x).term j=(A y).term j) := by
  intro u F A b k
  let Q := fun z => secondSource (failedMask J Δ g L (u z)) J Δ g (u z)
  have hb : 0≤b := by dsimp [b,generatorCost]; positivity
  have hk : 0≤k := by dsimp [k,quadraticRowSlope,generatorCost]; positivity
  have amp (j : Fin L) : ‖(Q y).term j‖≤b*|J|^2 := by
    change ‖inEigenbasis _ ((sweepQuadratic J Δ g (u y)).term j)‖≤_
    rw [norm_inEigenbasis]
    exact sweepQuadratic_norm hg cut (u y) j
  have sec (j : Fin L) : ‖(Q x).term j-(Q y).term j‖≤k*|J|^2*|x-y| := by
    have rows := (secondSource_rows_secant hg cut i ω x y hx hy).1
    exact (Finset.single_le_sum (f := fun a => ‖(Q x).term a-(Q y).term a‖)
      (fun a _ => norm_nonneg _) (Finset.mem_univ j)).trans rows
  have far (j : Fin L) (out : i∉ball j 23) : (Q x).term j=(Q y).term j := by
    exact (secondSource_rows_secant hg cut i ω x y hx hy).2 j
      (fun hi => out (ball_subset_ball (by simp : Nat.dist j.val j.val+5≤23) hi))
  exact secondGenerator_response_of_source (b := b) (k := k) hd hdg margin hb hk R hR i ω x y hx hy cx cy amp sec far

end BoundedMBL
