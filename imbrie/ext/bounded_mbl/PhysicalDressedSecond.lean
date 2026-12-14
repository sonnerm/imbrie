import imbrie.ext.bounded_mbl.DressedSecondRotation
import imbrie.ext.bounded_mbl.DressedQuadraticSources

/-! # A cubic physical remainder after the second perturbative rotation -/

open MBL Matrix NormedSpace MBL.Imbrie MBL.LightCone MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale Interaction
variable {L : ℕ}

/-- Give each transported quadratic source its fixed, clipped comparison ball. -/
def secondSource (F : Region L) (J Δ g : ℝ) (ω : Disorder) : Interaction L (Fin L) where
  region j := ball j 11
  term := (dimerTransport F J Δ ω (sweepQuadratic J Δ g ω)).term
  supported := dressedQuadratic_supported F J Δ g ω

private theorem ball_bound (V : Interaction L (Fin L)) (r : ℕ) (sub : ∀ j, V.region j⊆ball j r)
    {μ b : ℝ} (hm : 0≤μ) (hb : 0≤b) (amp : ∀ j, ‖V.term j‖≤b) :
    V.Bounded μ (((2*r+1:ℕ):ℝ)*Real.exp (μ*(2*r+1:ℕ))*b) := by
  intro i
  let w := Real.exp (μ*(2*r+1:ℕ))*b
  have fee (j) : V.weight μ j≤w := by
    apply mul_le_mul _ (amp j) (norm_nonneg _) (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr; apply mul_le_mul_of_nonneg_left _ hm
    exact_mod_cast (Finset.card_le_card (sub j)).trans (MFI.card_ball_le j r)
  refine le_trans (Finset.sum_le_sum (g := fun j : Fin L => if j∈ball i r then w else 0) fun j _ => ?_) ?_
  · by_cases h : i∈V.region j
    · have hit := sub j h
      have rev : j∈ball i r := by simpa [ball,and_comm] using hit
      simpa only [h,rev,ite_true] using fee j
    · simp only [h,ite_false]; split_ifs <;> first | exact le_rfl | exact mul_nonneg (Real.exp_pos _).le hb
  · rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
    have card : ((ball i r).card:ℝ) ≤ ((2*r+1:ℕ):ℝ) := by exact_mod_cast MFI.card_ball_le i r
    apply (mul_le_mul_of_nonneg_right card
      (show 0≤w by dsimp [w]; positivity)).trans_eq
    dsimp [w]; ring

theorem cubic_estimate {z b c t q : ℝ} (hz : 0≤z) (sm : z≤1)
    (hb : 0≤b) (hc : 0≤c) (ht : 0≤t) (hq : 0≤q) (half : q*z^2 ≤ 1/2) :
    t*z^3+(c*z+5*(b*z^2)+t*z^3)*(q*z^2)/(1-q*z^2) ≤
      (t+2*(c+5*b+t)*q)*z^3 := by
  have z2 : z^2≤z := by nlinarith only [mul_le_mul_of_nonneg_left sm hz]
  have z3 : z^3≤z := by nlinarith only [mul_le_mul_of_nonneg_left z2 hz,z2]
  have cost : c*z+5*(b*z^2)+t*z^3 ≤ (c+5*b+t)*z := by
    nlinarith only [mul_le_mul_of_nonneg_left z2 hb,mul_le_mul_of_nonneg_left z3 ht]
  have den : 0<1-q*z^2 := by linarith
  have numerator := mul_le_mul_of_nonneg_right cost (show 0≤q*z^2 by positivity)
  have div : (c*z+5*(b*z^2)+t*z^3)*(q*z^2)/(1-q*z^2) ≤ 2*(c+5*b+t)*q*z^3 := by
    apply (div_le_iff₀ den).mpr
    apply numerator.trans
    have l := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1-q*z^2 by linarith)
      (show 0≤2*(c+5*b+t)*q*z^3 by positivity)
    linarith only [l]
  linarith only [div]

/-- Physical input estimates shared by all choices of the second generator.
All three strength coefficients are independent of the hopping and volume. -/
theorem physical_second_inputs {g h : ℝ} (hg : 0<g) (hh : 0<h) :
    ∃ j b c t : ℝ, 0<j ∧ 0<b ∧ 0<c ∧ 0<t ∧ ∀ J Δ : ℝ, |J|≤j →
      |J|≤1 ∧ secondComparisonLoss 11 J≤h/8 ∧
      (4*Real.exp 1*secondGeneratorCost h b)*|J|^2≤1/2 ∧ ∀ L (ω : Disorder),
      let F := failedMask J Δ g L ω
      let Q := secondSource F J Δ g ω
      let D := islandDiagonal F J Δ ω
      let K := islandReserved F J Δ ω
      let E := dimerTransport F J Δ ω (sweepCubic J Δ g ω)
      Q.Bounded 3 (b*|J|^2) ∧ K.Intervals ∧ K.Bounded 2 (c*|J|) ∧ E.Intervals ∧ E.Bounded 2 (t*|J|^3) ∧
      inEigenbasis (dimerFrame F J Δ ω*sweepUnitary J Δ g ω) (boxHam J Δ ω 0 L)=
        D.total+K.total+Q.total+E.total := by
  obtain ⟨j₁,k₁,hj₁,_,one⟩ := regular_bare_start (η := 1) hg zero_lt_one
  obtain ⟨j₂,k₂,hj₂,hk₂,two⟩ := sweep_split_uniform hg
  let b := 23*Real.exp (3*23)*k₂
  let c := 3*Real.exp (2*3)*2
  let t := Real.exp 16*(9*k₂)
  let a := secondGeneratorCost h b
  let q := 4*Real.exp 1*a
  let loss := secondComparisonLoss 11 1
  have bp : 0<b := by dsimp [b]; positivity
  have cp : 0<c := by dsimp [c]; positivity
  have tp : 0<t := by dsimp [t]; positivity
  have ap : 0<a := by dsimp [a,secondGeneratorCost]; positivity
  have qp : 0<q := by dsimp [q]; positivity
  have lp : 0<loss := by dsimp [loss,secondComparisonLoss]; positivity
  refine ⟨min (min j₁ j₂) (min 1 (min (h/(8*loss)) (1/(2*q)))),b,c,t,
    lt_min (lt_min hj₁ hj₂) (lt_min zero_lt_one (lt_min (by positivity) (by positivity))),bp,cp,tp,?_⟩
  intro J Δ sm
  have left := sm.trans (min_le_left ..)
  have right := sm.trans (min_le_right ..)
  have z1 : |J|≤1 := right.trans (min_le_left ..)
  have rest := right.trans (min_le_right ..)
  have half : q*|J|^2≤1/2 := by
    have small := (le_div_iff₀ (by positivity : 0<2*q)).mp (rest.trans (min_le_right ..))
    have z2 : |J|^2≤|J| := by nlinarith only [mul_le_mul_of_nonneg_left z1 (abs_nonneg J)]
    nlinarith only [mul_le_mul_of_nonneg_left z2 qp.le,small]
  have fit : secondComparisonLoss 11 J≤h/8 := by
    have sm' := (le_div_iff₀ (by positivity : 0<8*loss)).mp (rest.trans (min_le_left ..))
    have eq : secondComparisonLoss 11 J=loss*|J| := by dsimp [loss,secondComparisonLoss]; rw [abs_one]; ring
    rw [eq]; linarith only [sm']
  refine ⟨z1,fit,half,?_⟩
  intro L ω F Q D K E
  have f := (one J Δ (left.trans (min_le_left ..)) L).2.1 ω
  obtain ⟨spl,ci,cb,amp⟩ := two J Δ (left.trans (min_le_right ..)) L ω
  have qb : Q.Bounded 3 (b*|J|^2) := by
    have bd := ball_bound Q 11 (fun _ => Finset.Subset.rfl) (by norm_num : (0:ℝ)≤3)
      (by positivity : 0≤k₂*|J|^2) (fun i => by simpa only [Q,secondSource,dimerTransport,islandTransport,norm_inEigenbasis] using amp i)
    intro i; exact (bd i).trans_eq (by dsimp [b]; norm_num; ring)
  have ki : K.Intervals := fun i nz => reservedPairs_intervals J (F \ isolatedDimers F) i
    (fun zero => nz (by simp [K,islandReserved,zero,inEigenbasis]))
  have kb : K.Bounded 2 (c*|J|) := by
    have bd := ball_bound K 1 (fun j i hi => by
      obtain ⟨a,b⟩ := (Finset.mem_filter.mp hi).2
      apply Finset.mem_filter.mpr; exact ⟨Finset.mem_univ _,by omega,b⟩)
      (by norm_num : (0:ℝ)≤2) (by positivity : 0≤2*|J|) (fun i => by
        change ‖inEigenbasis _ ((reservedPairs J _).term i)‖≤_
        rw [norm_inEigenbasis]; simp only [reservedPairs]; split_ifs
        · simpa using norm_cutBond_le J 0 i
        · simp)
    intro i; exact (bd i).trans_eq (by dsimp [c]; norm_num; ring)
  have ei : E.Intervals := islandTransport_intervals _ _ _ _ _ ci
  have eb : E.Bounded 2 (t*|J|^3) := by
    have bd := islandTransport_bound_at (islandPartition (isolatedDimers F)) (islandFrame_spec _ J Δ ω).2.1
      _ 4 (dimer_lengths F) (by norm_num : (0:ℝ)≤2) (by positivity) cb ci
    intro i; exact (bd i).trans_eq (by dsimp [t]; norm_num; ring)
  have first : inEigenbasis (sweepUnitary J Δ g ω) (boxHam J Δ ω 0 L)=partialHam J Δ ω 0 F+(sweepTail J Δ g ω).total := by
    rw [f]; congr 1
    simp [F,partialHam,failedSource,Interaction.select,Interaction.hopping,Interaction.total]
  have before : inEigenbasis (dimerFrame F J Δ ω*sweepUnitary J Δ g ω) (boxHam J Δ ω 0 L)=
      D.total+K.total+Q.total+E.total := by
    have comp (X : Op L) : inEigenbasis (dimerFrame F J Δ ω*sweepUnitary J Δ g ω) X=
        inEigenbasis (dimerFrame F J Δ ω) (inEigenbasis (sweepUnitary J Δ g ω) X) := by simp [inEigenbasis,mul_assoc]
    have dist (X Y : Op L) : inEigenbasis (dimerFrame F J Δ ω) (X+Y) =
        inEigenbasis (dimerFrame F J Δ ω) X + inEigenbasis (dimerFrame F J Δ ω) Y := by
      simp [inEigenbasis, mul_add, add_mul]
    rw [comp,first,spl,dist,dist,island_middle_split]
    have qeq : Q.total=inEigenbasis (dimerFrame F J Δ ω) (sweepQuadratic J Δ g ω).total :=
      islandTransport_total (islandPartition (isolatedDimers F)) (islandFrame_spec _ J Δ ω).2.1 _ 4 (dimer_lengths F)
    have eeq : E.total=inEigenbasis (dimerFrame F J Δ ω) (sweepCubic J Δ g ω).total :=
      islandTransport_total (islandPartition (isolatedDimers F)) (islandFrame_spec _ J Δ ω).2.1 _ 4 (dimer_lengths F)
    rw [qeq,eeq]; simp [D,K,add_assoc]
  exact ⟨qb,ki,kb,ei,eb,before⟩

/-- At fixed positive first and second thresholds, there is a single positive
hopping interval for every length and every disorder sample. The actual
first frame is followed by its guarded island repair and a simultaneous
rotation of the passing quadratic sources. Every rejected source stays
explicitly in the reserved operator. -/
theorem physical_dressed_second {g h : ℝ} (hg : 0<g) (hh : 0<h) :
    ∃ j k : ℝ, 0<j ∧ 0<k ∧ ∀ J Δ : ℝ, |J|≤j → ∀ L (ω : Disorder),
      let F := failedMask J Δ g L ω
      let Q := secondSource F J Δ g ω
      let B := secondRejected Q J Δ h ω 11
      let D := islandDiagonal F J Δ ω
      ∃ (A : Interaction L (Fin L)) (U : Frame L) (R : Interaction L (Region L)),
        (U : Op L)=exp A.total ∧ star A.total= -A.total ∧ A.Intervals ∧
        (∀ i, A.region i=ball i 23) ∧ A.Bounded 3 (k*|J|^2) ∧
        inEigenbasis (U*(dimerFrame F J Δ ω*sweepUnitary J Δ g ω)) (boxHam J Δ ω 0 L)=
          (D.total+Q.diagPart.total)+((islandReserved F J Δ ω).total+B.total)+R.total ∧
        R.Intervals ∧ R.Bounded 1 (k*|J|^3) := by
  obtain ⟨j,b,c,t,hj,bp,cp,tp,data⟩ := physical_second_inputs hg hh
  let a := secondGeneratorCost h b
  let q := 4*Real.exp 1*a
  have ap : 0<a := by dsimp [a,secondGeneratorCost]; positivity
  have qp : 0<q := by dsimp [q]; positivity
  refine ⟨j,max a (t+2*(c+5*b+t)*q),hj,ap.trans_le (le_max_left ..),?_⟩
  intro J Δ sm L ω F Q B D
  obtain ⟨z1,fit,half,input⟩ := data J Δ sm
  change q*|J|^2≤1/2 at half
  let K := islandReserved F J Δ ω
  let E := dimerTransport F J Δ ω (sweepCubic J Δ g ω)
  obtain ⟨qb,ki,kb,ei,eb,before⟩ := input L ω
  have aeq : secondGeneratorCost h (b*|J|^2)=a*|J|^2 := by dsimp [a,secondGeneratorCost]; ring
  have qeq : 4*Real.exp 1*secondGeneratorCost h (b*|J|^2)=q*|J|^2 := by rw [aeq]; dsimp [q]; ring
  obtain ⟨A,U,R,u,sk,ai,reg,ab,rot,ri,rb⟩ := rotate_dressed_sources F J Δ ω 11 Q K E
    (fun _ => rfl) (dressedQuadratic_hermitian F J Δ g ω) ki ei hh (by positivity) (by positivity) (by positivity)
    qb kb eb fit (by rw [qeq]; linarith only [half])
  refine ⟨A,U,R,u,sk,ai,reg,fun i => (ab i).trans (aeq.le.trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))),?_,ri,?_⟩
  · have comp (X : Op L) : inEigenbasis (U*(dimerFrame F J Δ ω*sweepUnitary J Δ g ω)) X=
        inEigenbasis U (inEigenbasis (dimerFrame F J Δ ω*sweepUnitary J Δ g ω) X) := by simp [inEigenbasis,mul_assoc]
    rw [comp,before]; exact rot
  · intro i
    apply (rb i).trans
    rw [qeq]
    exact (cubic_estimate (abs_nonneg J) z1 bp.le cp.le tp.le qp.le half).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end BoundedMBL
