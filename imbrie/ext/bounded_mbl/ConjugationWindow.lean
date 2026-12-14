import imbrie.ext.bounded_mbl.LocalConjugation
import imbrie.ext.bounded_mbl.SpectatorShell
import imbrie.ext.bounded_mbl.TransitionTail

/-! # Spatial tails of a conjugated interval observable -/

open MBL Matrix NormedSpace MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL.Interaction

universe u
variable {L : ℕ} {ι κ : Type u} [Fintype ι] [Fintype κ]

private theorem interval_union {S T : Finset (Fin L)}
    (hS : ∀ j ∈ S, ∀ k ∈ S, Finset.Icc j k ⊆ S)
    (hT : ∀ j ∈ T, ∀ k ∈ T, Finset.Icc j k ⊆ T) (meet : ¬ Disjoint S T) :
    ∀ j ∈ S ∪ T, ∀ k ∈ S ∪ T, Finset.Icc j k ⊆ S ∪ T := by
  obtain ⟨v,sv,tv⟩ := Finset.not_disjoint_iff.mp meet
  intro j hj k hk z hz
  obtain ⟨jz,zk⟩ := Finset.mem_Icc.mp hz
  by_cases le : z ≤ v
  · rcases Finset.mem_union.mp hj with sj | tj
    · exact Finset.mem_union_left _ (hS j sj v sv (Finset.mem_Icc.mpr ⟨jz,le⟩))
    · exact Finset.mem_union_right _ (hT j tj v tv (Finset.mem_Icc.mpr ⟨jz,le⟩))
  · rcases Finset.mem_union.mp hk with sk | tk
    · exact Finset.mem_union_left _ (hS v sv k sk (Finset.mem_Icc.mpr ⟨(le_of_not_ge le),zk⟩))
    · exact Finset.mem_union_right _ (hT v tv k tk (Finset.mem_Icc.mpr ⟨(le_of_not_ge le),zk⟩))

omit [Fintype ι] [Fintype κ] in
theorem bracket_intervals {A : Interaction L ι} {B : Interaction L κ}
    (ia : A.Intervals) (ib : B.Intervals) : (A.bracket B).Intervals := by
  intro ⟨x,y⟩ nz
  change A.term x*B.term y-B.term y*A.term x ≠ 0 at nz
  apply interval_union (ia x (fun h => nz (by simp [h]))) (ib y (fun h => nz (by simp [h])))
  intro dis
  exact nz (sub_eq_zero.mpr (commute_supported_disjoint (A.supported x) (B.supported y) dis).eq)

omit [Fintype ι] [Fintype κ] in
theorem nested_intervals {A : Interaction L ι} {B : Interaction L κ}
    (ia : A.Intervals) (ib : B.Intervals) (n : ℕ) : (nested A B n).Intervals := by
  induction n with
  | zero => exact ib
  | succ n ih => exact bracket_intervals ia ih

omit [Fintype ι] [Fintype κ] in
private theorem nested_anchor (A : Interaction L ι) (B : Interaction L κ) (i : Fin L)
    (anchor : ∀ x, i ∈ B.region x) (n : ℕ) : ∀ x, i ∈ (nested A B n).region x := by
  induction n with
  | zero => exact anchor
  | succ n ih => exact fun ⟨x,y⟩ => Finset.mem_union_right _ (ih y)

/-- Keep precisely the terms which leave the chosen spatial window. -/
def outside (B : Interaction L κ) (W : Finset (Fin L)) : Interaction L κ where
  region := B.region
  term x := if B.region x ⊆ W then 0 else B.term x
  supported x := by split_ifs <;> first | exact fun _ _ _ => Commute.zero_right _ | exact B.supported x

theorem inside_supported (B : Interaction L κ) (W : Finset (Fin L)) :
    MFI.SupportedOn W (B.total-(outside B W).total) := by
  rw [total,total,← Finset.sum_sub_distrib]
  intro j hj P
  apply Commute.sum_right
  intro x _
  by_cases h : B.region x ⊆ W
  · simpa only [outside,h,ite_true,sub_zero] using (B.supported x).mono h j hj P
  · simp [outside,h,Commute]

set_option maxHeartbeats 800000 in
/-- All orders of one dressing give a ball-supported approximant to a
conjugated observable and control the physical commutator of its tail.
All input terms of the observable contain the anchor site. -/
theorem conjugation_window (A : Interaction L ι) (B : Interaction L κ)
    (ia : A.Intervals) (ib : B.Intervals) (i : Fin L) (anchor : ∀ x, i ∈ B.region x)
    {μ ν a b : ℝ} (hν : 0 < ν) (h : ν < μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : A.Bounded μ a) (hB : B.Bounded μ b) (small : 4*Real.exp 1*a/(μ-ν) < 1)
    (J Δ : ℝ) (ω : Disorder) (o : ℕ) (fields : ∀ j : Fin L, |ω (o+j.val)| ≤ 1) (r : ℕ) :
    let q := 4*Real.exp 1*a/(μ-ν)
    let H := boxHam J Δ ω o L
    let Y := exp A.total*B.total*exp (-A.total)
    ∃ Z, MFI.SupportedOn (ball i r) Z ∧
      ‖Z-Y‖ ≤ Real.exp (-ν*r)*b/(1-q) ∧
      ‖H*(Z-Y)-(Z-Y)*H‖ ≤ (6*(1+2*|J|+|Δ|)*Real.exp (-(ν/2)*r)/(ν/2))*b/(1-q) := by
  let H := boxHam J Δ ω o L
  let q := 4*Real.exp 1*a/(μ-ν)
  let W := ball i r
  let N := nested A B
  let Y := exp A.total*B.total*exp (-A.total)
  let E (n : ℕ) := outside (N n) W
  let coef (n : ℕ) := (n.factorial : ℂ)⁻¹
  let tail (n : ℕ) := coef n • (E n).total
  let u := Real.exp (-ν*r)
  let v := 6*(1+2*|J|+|Δ|)*Real.exp (-(ν/2)*r)/(ν/2)
  have nonu : 0 ≤ u := (Real.exp_pos _).le
  have nonv : 0 ≤ v := by dsimp [v]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have bin (n : ℕ) : (∑ x, (E n).weight ν x)/n.factorial ≤ b*q^n := by
    refine le_trans ?_ (nested_coefficient_le A B hν.le h ha hb hA hB n i)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro x _
    simp only [nested_anchor A B i anchor n x,ite_true]
    by_cases hx : (N n).region x ⊆ W
    · simpa [E,outside,weight,hx] using (N n).weight_nonneg ν x
    · simp [E,outside,weight,hx,N]
  have bounds (n : ℕ) : ‖tail n‖ ≤ (u*b)*q^n ∧ ‖H*tail n-tail n*H‖ ≤ (v*b)*q^n := by
    have long (x) (hn : (E n).term x ≠ 0) : r ≤ ((E n).region x).card := by
      have leaves : ¬ (N n).region x ⊆ W := fun h => hn (by simp [E,outside,h])
      have nz : (N n).term x ≠ 0 := fun h => hn (by simp [E,outside,h])
      have hit : ¬ Disjoint ((N n).region x) (ball i 0) :=
        Finset.not_disjoint_iff.mpr ⟨i,nested_anchor A B i anchor n x,by simp [ball]⟩
      change r ≤ ((N n).region x).card
      exact crossing_size (nested_intervals ia ib n x nz) hit (by simpa [W] using leaves)
    obtain ⟨e,c⟩ := physical_tail_bounds (E n) J Δ ω o fields hν r long
    have scale (D : Op L) : ‖coef n • D‖ = ‖D‖/n.factorial := by simp [coef,norm_smul,div_eq_inv_mul]
    constructor
    · rw [show tail n=coef n • (E n).total from rfl,scale]
      refine (div_le_div_of_nonneg_right e (by positivity)).trans ?_
      change u*_/(_ : ℝ) ≤ _
      rw [mul_div_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left (bin n) nonu
    · change ‖H*(coef n • (E n).total)-(coef n • (E n).total)*H‖ ≤ _
      rw [mul_smul_comm,smul_mul_assoc,← smul_sub,scale]
      refine (div_le_div_of_nonneg_right c (by positivity)).trans ?_
      calc
        _ = v*((∑ x,(E n).weight ν x)/n.factorial) := by dsimp [v]; ring
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (bin n) nonv
  have geom := hasSum_geometric_of_lt_one hq small
  have sum := (geom.mul_left (u*b)).summable.of_norm_bounded (fun n => (bounds n).1)
  let D := ∑' n, tail n
  have hs : HasSum tail D := sum.hasSum
  refine ⟨Y-D,?_,?_,?_⟩
  · have hloc := (hasSum_conjugation A B).sub hs
    intro j hj P
    apply (hloc.mul_left (siteOp j P)).unique
    apply (hloc.mul_right (siteOp j P)).congr_fun
    intro n
    change _*(coef n • (N n).total-tail n) = (coef n • (N n).total-tail n)*_
    rw [show coef n • (N n).total-tail n = coef n • ((N n).total-(E n).total) by rw [smul_sub]]
    exact ((inside_supported (N n) W j hj P).smul_right (coef n)).eq
  · change ‖Y-D-Y‖ ≤ u*b/(1-q)
    rw [show Y-D-Y = -D by abel,norm_neg]
    simpa only [div_eq_mul_inv] using hs.norm_le_of_bounded (geom.mul_left (u*b)) (fun n => (bounds n).1)
  · change ‖H*(Y-D-Y)-(Y-D-Y)*H‖ ≤ v*b/(1-q)
    rw [show Y-D-Y = -D by abel,mul_neg,neg_mul,
      show -(H*D) - -(D*H) = -(H*D-D*H) by abel,norm_neg]
    simpa only [div_eq_mul_inv] using ((hs.mul_left H).sub (hs.mul_right H)).norm_le_of_bounded
      (geom.mul_left (v*b)) (fun n => (bounds n).2)

/-- The relative bounds required by physical gap transfer for an arbitrary
transition on the input window. The prefactor records its full initial size. -/
theorem conjugation_window_local (A : Interaction L ι) (ia : A.Intervals) (i : Fin L) (w p : ℕ)
    {μ ν a : ℝ} (hν : 0 < ν) (h : ν < μ) (ha : 0 ≤ a) (hA : A.Bounded μ a)
    (small : 4*Real.exp 1*a/(μ-ν) < 1)
    (J Δ : ℝ) (ω : Disorder) (o : ℕ) (fields : ∀ j : Fin L, |ω (o+j.val)| ≤ 1)
    (X : Op L) (supp : MFI.SupportedOn (ball i w) X) :
    let q := 4*Real.exp 1*a/(μ-ν)
    let f := Real.exp (μ*(ball i w).card)/(1-q)
    let H := boxHam J Δ ω o L
    let Y := exp A.total*X*exp (-A.total)
    ∃ Z, MFI.SupportedOn (ball i p) Z ∧ ‖Z-Y‖ ≤ (Real.exp (-ν*p)*f)*‖X‖ ∧
      ‖H*(Z-Y)-(Z-Y)*H‖ ≤ ((6*(1+2*|J|+|Δ|)*Real.exp (-(ν/2)*p)/(ν/2))*f)*‖X‖ := by
  let B : Interaction L PUnit.{u+1} := ⟨fun _ => ball i w,fun _ => X,fun _ => supp⟩
  let b := Real.exp (μ*(ball i w).card)*‖X‖
  have ib : B.Intervals := by
    intro _ _ j hj k hk z hz
    obtain ⟨le,lt⟩ := Finset.mem_Icc.mp hz
    change j.val ≤ z.val at le
    change z.val ≤ k.val at lt
    change z ∈ ball i w
    change j ∈ ball i w at hj
    change k ∈ ball i w at hk
    simp [ball] at hj hk ⊢
    omega
  have hb : B.Bounded μ b := by
    intro j
    by_cases hj : j ∈ ball i w <;> simp [B,weight,b,hj]
    positivity
  obtain ⟨Z,sup,z,c⟩ := conjugation_window A B ia ib i (fun _ => by simp [B,ball])
    hν h ha (show 0 ≤ b by dsimp [b]; positivity) hA hb small J Δ ω o fields p
  have eq : B.total = X := by simp [B,total]
  rw [eq] at z c
  exact ⟨Z,sup,z.trans_eq (by dsimp [b]; ring),c.trans_eq (by dsimp [b]; ring)⟩

end BoundedMBL.Interaction

namespace BoundedMBL

/-- A physical interval gap can be used after one quasi-local conjugation
without assuming any exact support or tail estimate for the pulled-back transition. -/
theorem BoxSep.dressed_gap_of_generator {L : ℕ} {ι : Type*} [Fintype ι]
    (A : Interaction L ι) (ia : A.Intervals) (i : Fin L) (w p : ℕ)
    {μ ν a : ℝ} (hν : 0 < ν) (h : ν < μ) (ha : 0 ≤ a) (hA : A.Bounded μ a)
    (small : 4*Real.exp 1*a/(μ-ν) < 1)
    {J Δ g : ℝ} {ω : Disorder} {o : ℕ} (fields : ∀ j : Fin L, |ω (o+j.val)| ≤ 1)
    (box : BoxSep J Δ ω (o+residualStart i p) (residualLength i p) g) (hg : 0 < g)
    (U : unitaryGroup (Config L) ℂ)
    (frame : ∀ X, (Unitary.conjStarAlgAut ℂ (Op L) U).symm X = exp A.total*X*exp (-A.total))
    {e : Config L → ℝ} {F : Finset (Fin L)} (sub : F ⊆ ball i w) {η : ℝ} (hη : 0 ≤ η)
    (variation : ∀ s t, (∀ j ∉ F, s j=t j) → ∀ z : Config L,
      |(e s-e t)-(e (splice (ball i w) s z)-e (splice (ball i w) t z))| ≤ η)
    {R : Fin L → Op L} (T : Fin L → Finset (Fin L)) (hs : ∀ j, MFI.SupportedOn (T j) (R j))
    (form : inEigenbasis U (boxHam J Δ ω o L) = diagonal (fun s => (e s : ℂ)) + ∑ j,R j)
    {s t : Config L} (ne : s ≠ t) (out : ∀ j ∉ F, s j=t j) :
    let q := 4*Real.exp 1*a/(μ-ν)
    let f := Real.exp (μ*(ball i w).card)/(1-q)
    let ε := Real.exp (-ν*p)*f
    let k := 6*(1+2*|J|+|Δ|)*Real.exp (-(ν/2)*p)/(ν/2)*f
    (g*(1-ε-Real.sqrt (ε*(2+ε)))-4*k)/4-η -
      2*∑ j ∈ Finset.univ.filter (fun j => ¬ Disjoint (T j) (ball i w)), ‖R j‖ ≤ |e s-e t| := by
  have hden := sub_pos.mpr small
  apply box.dressed_transition_gap_tail i hg U sub hη variation (by positivity) _ T hs form ne out
  intro X hx _
  obtain ⟨Z,supp,tail,comm⟩ := A.conjugation_window_local ia i w p hν h ha hA small J Δ ω o fields X hx
  let Y := (Unitary.conjStarAlgAut ℂ (Op L) U).symm X
  have same : ‖Y‖ = ‖X‖ := by
    rw [← norm_inEigenbasis U Y]
    exact congrArg norm ((Unitary.conjStarAlgAut ℂ (Op L) U).apply_symm_apply X)
  refine ⟨Z,supp,?_,?_⟩ <;> rw [same,frame] <;> assumption

end BoundedMBL
