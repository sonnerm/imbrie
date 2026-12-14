import imbrie.ext.bounded_mbl.DressedSecondGenerator

/-! # Canonical support pieces of the cubic outgoing interaction -/

open MBL Matrix NormedSpace MBL.LightCone MBL.Imbrie
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale Interaction
variable {L : ℕ}

local instance : NormedAlgebra ℚ (Op L) := NormedAlgebra.restrictScalars ℚ ℂ (Op L)

def secondFrame (F : Region L) (J Δ g h : ℝ) (ω : Disorder) : Frame L :=
  ⟨exp (secondGenerator F J Δ g h ω).total, exp_mem_unitary_of_mem_skewAdjoint (secondGenerator_skew ..)⟩

def transportCoeff (n : ℕ) : ℝ := if n=0 then 0 else (n.factorial:ℝ)⁻¹

theorem transportCoeff_bounds (n : ℕ) : 0≤transportCoeff n ∧ transportCoeff n≤(n.factorial:ℝ)⁻¹ := by
  by_cases h : n=0 <;> simp [transportCoeff,h]

def secondKept (F : Region L) (J Δ g h : ℝ) (ω : Disorder) :=
  let Q := secondSource F J Δ g ω
  (((islandReserved F J Δ ω).append Q.diagPart).append (secondRejected Q J Δ h ω 11)).append
    (dimerTransport F J Δ ω (sweepCubic J Δ g ω))

def secondCubicError (F : Region L) (J Δ g h : ℝ) (ω : Disorder) :=
  let A := secondGenerator F J Δ g h ω
  let V := secondPassingSource F J Δ g h ω
  let E := dimerTransport F J Δ ω (sweepCubic J Δ g ω)
  ((E.append (lieTail A V elimCoeff)).append
    (lieTail A (secondKept F J Δ g h ω) transportCoeff)).bySupport

theorem rotated_pass {ι κ : Type} [Fintype ι] [Fintype κ] (A : Interaction L ι) (V : Interaction L κ)
    (D : Op L) (cancel : A.total*D-D*A.total= -V.total)
    (hs : HasSum (fun n => (scaled (elimCoeff n) (nested A V n)).total) (lieTail A V elimCoeff).total) :
    exp A.total*(D+V.total)*exp (-A.total)=D+(lieTail A V elimCoeff).total := by
  let Z := scaled 0 V
  have z : Z.total=0 := by simp [Z,scaled_total]
  have h := hasSum_elimination A V Z D (by rw [cancel,z]; abel)
  have van (n : ℕ) : (nested A Z n).total=0 := by rw [← ad_pow_total,z,map_zero]
  simp only [van,smul_zero,add_zero] at h
  have eq := h.unique (by simpa only [scaled_total] using hs)
  rw [← eq]; abel

theorem rotated_kept {ι κ : Type} [Fintype ι] [Fintype κ] (A : Interaction L ι) (T : Interaction L κ)
    (hs : HasSum (fun n => (scaled (transportCoeff n) (nested A T n)).total) (lieTail A T transportCoeff).total) :
    exp A.total*T.total*exp (-A.total)=T.total+(lieTail A T transportCoeff).total := by
  have c := hasSum_conjugation A T
  have base : (nested A T 0).total=T.total := by simpa using (ad_pow_total A T 0).symm
  have one : HasSum (fun n : ℕ => if n=0 then T.total else 0) T.total := hasSum_ite_eq 0 _
  apply c.unique
  apply (one.add hs).congr_fun
  intro n
  by_cases h : n=0
  · subst n; simp [transportCoeff,scaled_total,base]
  · simp [transportCoeff,scaled_total,h]

theorem secondKept_bounded (F : Region L) (J Δ g h : ℝ) (ω : Disorder) {b c t : ℝ}
    (qb : (secondSource F J Δ g ω).Bounded 3 b) (kb : (islandReserved F J Δ ω).Bounded 2 c)
    (eb : (dimerTransport F J Δ ω (sweepCubic J Δ g ω)).Bounded 2 t) :
    (secondKept F J Δ g h ω).Bounded 2 (((c+b)+2*b)+t) := by
  classical
  apply bounded_append _ eb
  apply bounded_append _ ((bounded_select _ ((secondSource F J Δ g ω).offPart_bound qb)).weaken (by norm_num))
  apply bounded_append kb
  intro i
  have weak := qb.weaken (by norm_num : (2:ℝ)≤3) i
  refine (Finset.sum_le_sum (fun j _ => ?_)).trans weak
  by_cases hit : i∈(secondSource F J Δ g ω).region j
  · simp only [diagPart,weight,hit,ite_true]
    exact mul_le_mul_of_nonneg_left (norm_realDiag _) (Real.exp_pos _).le
  · simp [diagPart,hit]

theorem canonical_second_step (F : Region L) (J Δ g h : ℝ) (ω : Disorder) (hp : 0<h) {b c t : ℝ}
    (bp : 0≤b) (cp : 0≤c) (tp : 0≤t) (fit : secondComparisonLoss 11 J≤h/8)
    (qb : (secondSource F J Δ g ω).Bounded 3 b) (ki : (islandReserved F J Δ ω).Intervals)
    (kb : (islandReserved F J Δ ω).Bounded 2 c) (ei : (dimerTransport F J Δ ω (sweepCubic J Δ g ω)).Intervals)
    (eb : (dimerTransport F J Δ ω (sweepCubic J Δ g ω)).Bounded 2 t) :
    let D := islandDiagonal F J Δ ω
    let Q := secondSource F J Δ g ω
    let K := islandReserved F J Δ ω
    let E := dimerTransport F J Δ ω (sweepCubic J Δ g ω)
    let B := secondRejected Q J Δ h ω 11
    let R := secondCubicError F J Δ g h ω
    let q := 4*Real.exp 1*secondGeneratorCost h b
    q<1 → inEigenbasis (secondFrame F J Δ g h ω) (D.total+K.total+Q.total+E.total)=
        (D.total+Q.diagPart.total)+(K.total+B.total)+R.total ∧
      R.Intervals ∧ R.Bounded 1 (t+(c+5*b+t)*q/(1-q)) := by
  classical
  intro D Q K E B R q small
  let A := secondGenerator F J Δ g h ω
  let P := secondPassingSource F J Δ g h ω
  let T := secondKept F J Δ g h ω
  have ga := (secondGenerator_bounded F J Δ g ω hp bp fit qb).weaken (by norm_num : (2:ℝ)≤3)
  have va := (bounded_select (secondPass J Δ h ω 11) (Q.offPart_bound qb)).weaken (by norm_num : (2:ℝ)≤3)
  have ai := secondGenerator_intervals F J Δ g h ω
  have qi := intervals_of_balls (V := Q) id (fun _ => 11) (fun _ => rfl)
  have pi : P.Intervals := intervals_select (Q.part_intervals qi).2 _
  have ti : T.Intervals := intervals_append (intervals_append (intervals_append ki (Q.part_intervals qi).1)
    (intervals_select (Q.part_intervals qi).2 _)) ei
  have ap : 0 ≤ secondGeneratorCost h b := by unfold secondGeneratorCost; positivity
  have ne (j : Fin L) : (A.region j).Nonempty := ⟨j,by change j∈ball j 23; simp [ball]⟩
  have sb : 4*Real.exp 1*secondGeneratorCost h b/(2-1)<1 := by simpa only [show (2:ℝ)-1=1 by norm_num,div_one] using small
  have pass := lieTail_cert_of_nonempty A P elimCoeff (by norm_num [elimCoeff]) elimCoeff_bounds (Or.inl ne) ai pi
    (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<2) ap (by positivity) ga va sb
  have kept := lieTail_cert_of_nonempty A T transportCoeff (by simp [transportCoeff]) transportCoeff_bounds
    (Or.inl ne) ai ti (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<2) ap (by positivity) ga (secondKept_bounded F J Δ g h ω qb kb eb) sb
  have hx := rotated_pass A P D.total (secondGenerator_cancel F J Δ g ω hp fit) pass.2.2.1
  have ht := rotated_kept A T kept.2.2.1
  have spl : Q.total=Q.diagPart.total+(P.total+B.total) := by
    have sp : Q.offPart.total=P.total+B.total := select_complement _ (secondPass J Δ h ω 11)
    rw [← sp,offPart_total,diagPart_total]; abel
  have tt : T.total=K.total+Q.diagPart.total+B.total+E.total := by simp [T,secondKept,append_total]; rfl
  refine ⟨?_,grouped_intervals (intervals_append (intervals_append ei pass.1) kept.1),?_⟩
  · have eq : D.total+K.total+Q.total+E.total=(D.total+P.total)+T.total := by rw [spl,tt]; abel
    change exp A.total*_ *star (exp A.total)=_
    rw [star_exp,secondGenerator_skew,eq,mul_add,add_mul,hx,ht,tt]
    simp only [R,secondCubicError,bySupport_total,append_total]; change _ = _ + (E.total+_+_); abel
  · have both := bySupport_bounded (bounded_append (bounded_append (eb.weaken (by norm_num : (1:ℝ)≤2)) pass.2.1) kept.2.1)
    intro i; apply (both i).trans_eq
    simp only [show (2:ℝ)-1=1 by norm_num,div_one,q]; ring

theorem canonical_physical_second {g h : ℝ} (gp : 0<g) (hp : 0<h) :
    ∃ j k : ℝ, 0<j ∧ 0<k ∧ ∀ J Δ : ℝ, |J|≤j → ∀ L (ω : Disorder),
      let F := failedMask J Δ g L ω
      let Q := secondSource F J Δ g ω
      let A := secondGenerator F J Δ g h ω
      let U := secondFrame F J Δ g h ω
      let R := secondCubicError F J Δ g h ω
      A.Bounded 3 (k*|J|^2) ∧
      inEigenbasis (U*(dimerFrame F J Δ ω*sweepUnitary J Δ g ω)) (boxHam J Δ ω 0 L)=
        ((islandDiagonal F J Δ ω).total+Q.diagPart.total)+
        ((islandReserved F J Δ ω).total+(secondRejected Q J Δ h ω 11).total)+R.total ∧
      R.Intervals ∧ R.Bounded 1 (k*|J|^3) := by
  obtain ⟨j,b,c,t,hj,bp,cp,tp,data⟩ := physical_second_inputs gp hp
  let a := secondGeneratorCost h b
  let q := 4*Real.exp 1*a
  have ap : 0<a := by dsimp [a,secondGeneratorCost]; positivity
  have qp : 0<q := by dsimp [q]; positivity
  refine ⟨j,max a (t+2*(c+5*b+t)*q),hj,ap.trans_le (le_max_left ..),?_⟩
  intro J Δ sm L ω F Q A U R
  obtain ⟨z1,fit,half,input⟩ := data J Δ sm
  obtain ⟨qb,ki,kb,ei,eb,before⟩ := input L ω
  have aeq : secondGeneratorCost h (b*|J|^2)=a*|J|^2 := by dsimp [a,secondGeneratorCost]; ring
  have qeq : 4*Real.exp 1*secondGeneratorCost h (b*|J|^2)=q*|J|^2 := by rw [aeq]; dsimp [q]; ring
  obtain ⟨rot,ri,rb⟩ := canonical_second_step F J Δ g h ω hp (by positivity) (by positivity) (by positivity)
    fit qb ki kb ei eb (by rw [qeq]; linarith only [half])
  refine ⟨fun i => ((secondGenerator_bounded F J Δ g ω hp (by positivity) fit qb) i).trans
    (aeq.le.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))),?_,ri,?_⟩
  · have comp (X : Op L) : inEigenbasis (U*(dimerFrame F J Δ ω*sweepUnitary J Δ g ω)) X=
        inEigenbasis U (inEigenbasis (dimerFrame F J Δ ω*sweepUnitary J Δ g ω) X) := by simp [inEigenbasis,mul_assoc]
    rw [comp,before]; exact rot
  · intro i; apply (rb i).trans; rw [qeq]
    exact (cubic_estimate (abs_nonneg J) z1 bp.le cp.le tp.le qp.le half).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end BoundedMBL
