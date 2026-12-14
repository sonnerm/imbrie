import imbrie.ext.bounded_mbl.DressedSecondGap
import imbrie.ext.bounded_mbl.SecondBoxLaw

/-! # Eliminating quadratic sources in the repaired energy basis -/

open MBL Matrix NormedSpace MBL.Imbrie MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal
noncomputable section
namespace BoundedMBL
open Multiscale Interaction
variable {L : ℕ}

def secondPass (J Δ g : ℝ) (ω : Disorder) (r : ℕ) (j : Fin L) :=
  BoxSep J Δ ω (residualStart j (r+16)) (residualLength j (r+16)) g

def secondRejected (Q : Interaction L (Fin L)) (J Δ g : ℝ) (ω : Disorder) (r : ℕ) :=
  open Classical in Q.offPart.select fun j => ¬ secondPass J Δ g ω r j

def secondGeneratorCost (g b : ℝ) := ((2/(g/8))*Real.exp (3*(2*12)))*(25*(2*b))

def secondComparisonLoss (r : ℕ) (J : ℝ) :=
  2*((2*(r+12)+1 : ℕ)*(Real.exp 8*(9*(4*Real.exp 2*|J|))))

private theorem diagonal_bound (Q : Interaction L (Fin L)) {μ b : ℝ} (h : Q.Bounded μ b) :
    Q.diagPart.Bounded μ b := by
  intro i
  refine (Finset.sum_le_sum (fun j _ => ?_)).trans (h i)
  by_cases hit : i∈Q.region j
  · simp only [Interaction.diagPart,weight,hit,ite_true]
    exact mul_le_mul_of_nonneg_left (norm_realDiag _) (Real.exp_pos _).le
  · simp [Interaction.diagPart,hit]

private theorem off_herm (Q : Interaction L (Fin L)) (herm : ∀ j, (Q.term j).IsHermitian) (j : Fin L) :
    (Q.offPart.term j).IsHermitian ∧ (Q.offPart.term j).diag=0 := by
  change ((Q.term j)-realDiag (Q.term j)).IsHermitian ∧ _
  constructor
  · apply (herm j).sub
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    funext s; simp
  · ext s
    have h := (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr ((herm j).apply s s)
    change Q.term j s s - realDiag (Q.term j) s s=0
    simp only [realDiag,diagonal_apply_eq,sub_eq_zero]
    apply Complex.ext <;> simp [h]

/-- The uneliminated input is recorded as the old reserved interaction plus
exactly the failed off-diagonal sources. A single rotation eliminates all
passing sources. The bill includes its action on the diagonal shifts, the
old cores, the failed sources, and the entire incoming cubic error. -/
theorem rotate_dressed_sources {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : Region L) (J Δ : ℝ) (ω : Disorder) (r : ℕ)
    (Q : Interaction L (Fin L)) (K : Interaction L ι) (E : Interaction L κ)
    (reg : ∀ j, Q.region j=ball j r) (herm : ∀ j, (Q.term j).IsHermitian)
    (ki : K.Intervals) (ei : E.Intervals)
    {g b c t : ℝ} (hg : 0<g) (hb : 0≤b) (hc : 0≤c) (ht : 0≤t)
    (hQ : Q.Bounded 3 b) (hK : K.Bounded 2 c) (hE : E.Bounded 2 t)
    (margin : secondComparisonLoss r J≤g/8) :
    let D := islandDiagonal F J Δ ω
    let B := secondRejected Q J Δ g ω r
    let a := secondGeneratorCost g b
    let q := 4*Real.exp 1*a
    q<1 → ∃ (A : Interaction L (Fin L)) (U : Frame L) (R : Interaction L (Region L)),
      (U : Op L)=exp A.total ∧ star A.total= -A.total ∧ A.Intervals ∧
      (∀ j, A.region j=ball j (r+12)) ∧ A.Bounded 3 a ∧
      inEigenbasis U (D.total+K.total+Q.total+E.total)=
        (D.total+Q.diagPart.total)+(K.total+B.total)+R.total ∧
      R.Intervals ∧ R.Bounded 1 (t+(c+5*b+t)*q/(1-q)) := by
  classical
  intro D B a q small
  let pass := secondPass (L := L) J Δ g ω r
  let V := Q.offPart.select pass
  have vi (j) : V.region j=ball j r := reg j
  have vh (j) : (V.term j).IsHermitian := by
    by_cases h : pass j <;> simp [V,select,h,(off_herm Q herm j).1]
  have vo (j) : (V.term j).diag=0 := by
    by_cases h : pass j <;> simp [V,select,h,(off_herm Q herm j).2]
  have dloc := islandDiagonal_local F J Δ ω
  have ld : (D.long 12).Bounded 3 0 := by
    have zero (I) : (D.long 12).term I=0 := by
      by_cases h : (D.region I).card≥12
      · have z : D.term I=0 := by
          by_contra nz
          exact (Nat.not_le_of_lt (Nat.lt_of_le_of_lt (dloc.2.2 I nz) (by decide))) h
        simp [long,select,z]
      · simp [long,select,h]
    intro i; simp [weight,zero]
  have test (j) (nz : V.term j≠0) (s t : Config L) (ne : s≠t) (ag : ∀ k∉V.region j,s k=t k) :
      g/8 ≤ |(D.short 12).energy s-(D.short 12).energy t| := by
    have p : pass j := by by_contra no; exact nz (by simp [V,select,no])
    have w := islandDiagonal_gap F J Δ ω j r hg p s t ne (by simpa only [← vi j] using ag)
    rw [show D.short 12=D from islandDiagonal_short ..]
    change g/4-secondComparisonLoss r J ≤ _ at w
    linarith only [w,margin]
  have boundV := bounded_select pass (Q.offPart_bound hQ)
  have va : 0≤a := by dsimp [a,secondGeneratorCost]; positivity
  have sb : 4*Real.exp 1*a/(2-1)<1 := by simpa only [show (2:ℝ)-1=1 by norm_num,div_one] using small
  obtain ⟨A,U,P,hU,sk,ra,sa,elim,pi,pb⟩ := nonresonant_step_of_short_gap D V dloc.1 dloc.2.1 id
    (fun _ => r) 12 vi vh vo (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<2)
    (by norm_num : (2:ℝ)<3) (by positivity) le_rfl (by positivity : 0<g/8) ld boundV test (by simpa [a,secondGeneratorCost] using sb)
  have ha : A.Bounded 3 a := by simpa [a,secondGeneratorCost] using sa
  have hp : P.Bounded 1 ((2*b)*q/(1-q)) := by
    simpa [q,a,secondGeneratorCost,show (2:ℝ)-1=1 by norm_num] using pb
  have ai := intervals_of_balls id (fun _ => r+12) ra
  have qi := intervals_of_balls id (fun _ => r) reg
  let T := ((K.append Q.diagPart).append B).append E
  have ti : T.Intervals := intervals_append (intervals_append (intervals_append ki (Q.part_intervals qi).1)
    (intervals_select (Q.part_intervals qi).2 _)) ei
  have tb : T.Bounded 2 (((c+b)+2*b)+t) := bounded_append (bounded_append (bounded_append hK
    ((diagonal_bound Q hQ).weaken (by norm_num))) ((bounded_select _ (Q.offPart_bound hQ)).weaken (by norm_num))) hE
  obtain ⟨Z,ret,zi,zb⟩ := retained_correction_of_nonempty A T ai ti
    (Or.inl fun j => ⟨j,by simp [ra,ball]⟩) (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<2)
    va (by positivity) (ha.weaken (by norm_num)) tb sb
  have rot : inEigenbasis U T.total=T.total+Z.total := by simpa only [inEigenbasis,hU,star_exp,sk] using ret
  have zcost : Z.Bounded 1 ((((c+b)+2*b)+t)*q/(1-q)) := by simpa [q,show (2:ℝ)-1=1 by norm_num] using zb
  have spl : Q.total=Q.diagPart.total+(V.total+B.total) := by
    have sp : Q.offPart.total=V.total+B.total := select_complement _ pass
    rw [← sp,offPart_total,diagPart_total]; abel
  have tt : T.total=K.total+Q.diagPart.total+B.total+E.total := by simp [T,append_total]
  let R := ((E.append P).append Z).bySupport
  refine ⟨A,U,R,hU,sk,ai,ra,ha,?_,grouped_intervals (intervals_append (intervals_append ei pi) zi),?_⟩
  · have eq : D.total+K.total+Q.total+E.total=(D.total+V.total)+T.total := by rw [spl,tt]; abel
    rw [eq,show inEigenbasis U ((D.total+V.total)+T.total)=inEigenbasis U (D.total+V.total)+inEigenbasis U T.total by
      simp [inEigenbasis,mul_add,add_mul],elim,rot,tt]
    simp only [R,bySupport_total,append_total]; abel
  · have h := bySupport_bounded (bounded_append (bounded_append (hE.weaken (by norm_num : (1:ℝ)≤2)) hp) zcost)
    intro i; exact (h i).trans_eq (by ring)

end BoundedMBL
