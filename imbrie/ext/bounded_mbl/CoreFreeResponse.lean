import imbrie.ext.bounded_mbl.CoreFreeScheduled
import imbrie.ext.bounded_mbl.LieFieldResponse

/-! # Field secants of the canonical graded rotation on a common passing set -/

open MBL Matrix MBL.Imbrie
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.Interaction
open Multiscale

variable {L : ℕ} {ι κ χ : Type} [Fintype ι] [Fintype κ] [Fintype χ]

theorem short_piece (D : Interaction L κ) (d : ℕ) (S : Region L) :
    (D.short d).piece S = if S.card < d then D.piece S else 0 := by
  classical
  by_cases h : S.card < d
  · simp only [h,ite_true,piece,short,select]
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : D.region j=S <;> simp [e,h]
  · simp only [h,ite_false,piece,short,select]
    apply Finset.sum_eq_zero
    intro j _
    by_cases e : D.region j=S <;> simp [e,h]

private theorem energy_bySupport (D : Interaction L κ) (s : Config L) :
    D.bySupport.energy s = D.energy s := by
  have e := congrArg (fun T : Op L => (T s s).re) D.bySupport_total
  simpa only [energy,total,Matrix.sum_apply,Complex.re_sum] using e

/-- Only short diagonal pieces that meet the changed spins enter a transition
secant. The two diagonal decompositions may have different index types. -/
theorem short_transition_secant (D : Interaction L κ) (E : Interaction L χ) (d : ℕ)
    (F : Region L) (s t : Config L) (out : ∀ j ∉ F, s j=t j) :
    |((D.short d).energy s-(D.short d).energy t)-((E.short d).energy s-(E.short d).energy t)| ≤
      2*∑ S : Region L, if S.card < d ∧ ¬Disjoint S F then ‖D.piece S-E.piece S‖ else 0 := by
  classical
  let Q := difference (D.short d).bySupport (E.short d).bySupport rfl
  have eq (u : Config L) : Q.energy u = (D.short d).energy u-(E.short d).energy u := by
    rw [← energy_bySupport (D.short d),← energy_bySupport (E.short d)]
    simp only [Q,energy,difference,Matrix.sub_apply,Complex.sub_re,Finset.sum_sub_distrib]
  rw [show ((D.short d).energy s-(D.short d).energy t)-((E.short d).energy s-(E.short d).energy t)
    = Q.energy s-Q.energy t by rw [eq,eq]; ring]
  rw [energy,energy,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro S _
  by_cases hs : S.card < d
  · by_cases dis : Disjoint S F
    · have z := Q.diagonal_entry_congr S s t (fun j hj => out j (Finset.disjoint_left.mp dis hj))
      simp [dis,z]
    · have val (u : Config L) := (Complex.abs_re_le_norm ((Q.term S) u u)).trans (entry_le_norm _ u u)
      have term : Q.term S=D.piece S-E.piece S := by simp [Q,difference,bySupport,short_piece,hs]
      simp only [hs,dis,not_false_eq_true,and_self,ite_true]
      exact (abs_sub ..).trans ((add_le_add (val s) (val t)).trans_eq (by rw [term]; ring))
  · simp [Q,difference,bySupport,short_piece,hs]

private theorem pass_gap {D : Interaction L κ} (ints : D.Intervals) (i : Fin L) (r d : ℕ)
    {g : ℝ} (test : LocalTransitionPass (D.short d) (ball i r) (ball i (r+d)) g 0)
    {s t : Config L} (ne : s≠t) (out : ∀ j ∉ ball i r, s j=t j) :
    g ≤ |(D.short d).energy s-(D.short d).energy t| := by
  let F := ball i r
  let W := ball i (r+d)
  let fix (s : Config L) := splice W s 0
  have sub : F ⊆ W := by intro j hj; simp [F,W,ball] at hj ⊢; omega
  have agree j (hj : j∉F) : fix s j=fix t j := by
    by_cases h : j∈W <;> simp [fix,splice,h,out j hj]
  have sep : fix s≠fix t := by
    intro he
    apply ne
    funext j
    by_cases hj : j∈F
    · simpa [fix,splice,sub hj] using congrFun he j
    · exact out j hj
  have ext0 (u : Config L) j (hj : j∉W) : fix u j=0 := by simp [fix,splice,hj]
  have bound := test (fix s) (fix t) sep agree (ext0 s) (ext0 t)
  rw [D.short_local ints i r d s t out 0]
  simpa only [add_zero] using bound

/-- The source difference costs one inverse gap. The change of the diagonal
costs two, and only acts on diagonal pieces intersecting the source. -/
theorem graded_generator_term_secant (D : Interaction L κ) (E : Interaction L χ)
    (di : D.Intervals) (ei : E.Intervals) (i : Fin L) (r d : ℕ) (V U : Op L)
    (vs : MFI.SupportedOn (ball i r) V) (us : MFI.SupportedOn (ball i r) U)
    {g : ℝ} (hg : 0<g)
    (px : LocalTransitionPass (D.short d) (ball i r) (ball i (r+d)) g 0)
    (py : LocalTransitionPass (E.short d) (ball i r) (ball i (r+d)) g 0) :
    ‖swGenerator (D.short d).energy V-swGenerator (E.short d).energy U‖ ≤
      (2/g)*‖V-U‖ + (4/g^2)*‖U‖*
        ∑ S : Region L, if S.card < d ∧ ¬Disjoint S (ball i r) then ‖D.piece S-E.piece S‖ else 0 := by
  classical
  let F := ball i r
  let label (s : Config L) := fun j : {j // j ∉ F} => s j
  have out {s t : Config L} (same : label s=label t) (j : Fin L) (hj : j∉F) :
      s j=t j := congrFun same ⟨j,hj⟩
  have sector {T : Op L} (hT : MFI.SupportedOn F T) (s t : Config L) (diff : label s≠label t) :
      T s t=0 := by
    by_contra nz
    apply diff
    funext j
    by_contra flip
    exact nz (HeavyTail.apply_eq_zero_of_commute_z _ j.val (hT _ j.property (pauli 2)).symm s t flip)
  have sub : MFI.SupportedOn F (V-U) := fun j hj P => (vs j hj P).sub_right (us j hj P)
  have gx s t (ne : s≠t) (same : label s=label t) := pass_gap di i r d px ne (out same)
  have gy s t (ne : s≠t) (same : label s=label t) := pass_gap ei i r d py ne (out same)
  let fee := ∑ S : Region L, if S.card < d ∧ ¬Disjoint S F then ‖D.piece S-E.piece S‖ else 0
  have fnn : 0≤fee := Finset.sum_nonneg fun S _ => by split_ifs <;> positivity
  have a := swGenerator_bound label _ _ (sector sub) hg gx
  have b := swGenerator_difference label _ _ U (sector us) hg hg (show 0≤2*fee by positivity)
    gx gy (fun s t same => short_transition_secant D E d F s t (out same))
  have split : swGenerator (D.short d).energy V-swGenerator (E.short d).energy U =
      swGenerator (D.short d).energy (V-U)+(swGenerator (D.short d).energy U-swGenerator (E.short d).energy U) := by
    ext s t
    simp only [swGenerator,Matrix.of_apply,Matrix.sub_apply,Matrix.add_apply,mul_sub]
    abel
  rw [split]
  exact (norm_add_le ..).trans ((add_le_add a b).trans_eq (by change _ = (2/g)*‖V-U‖+(4/g^2)*‖U‖*fee; ring))

/-- The cardinality counts possible changed sites in each short diagonal
piece. Pieces of cardinality at least the cutoff disappear exactly. -/
def shortDiagonalResponse (D : Interaction L κ) (E : Interaction L χ) (d : ℕ) : ℝ :=
  ∑ S : Region L, if S.card<d then S.card*‖D.piece S-E.piece S‖ else 0

theorem shortDiagonalResponse_le (D : Interaction L κ) (E : Interaction L χ) (d : ℕ)
    {τ : ℝ} (ht : 0<τ) : shortDiagonalResponse D E d ≤ responseMass τ D E / τ := by
  rw [le_div_iff₀ ht,shortDiagonalResponse,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro S _
  by_cases short : S.card<d
  · simp only [short,ite_true]
    have one := Real.add_one_le_exp (τ*S.card)
    calc
      _ = (τ*S.card)*‖D.piece S-E.piece S‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [one]) (norm_nonneg _)
  · simp only [short,ite_false,zero_mul]
    positivity

private theorem sum_touch_response (C : Interaction L ι) {μ b : ℝ} (bound : C.Bounded μ b)
    (D : Interaction L κ) (E : Interaction L χ) (d : ℕ) :
    (∑ x, C.weight μ x*∑ S : Region L, if S.card<d ∧ ¬Disjoint S (C.region x)
      then ‖D.piece S-E.piece S‖ else 0) ≤ b*shortDiagonalResponse D E d := by
  classical
  simp only [Finset.mul_sum,shortDiagonalResponse]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro S _
  by_cases short : S.card<d
  · simp only [short,true_and,ite_true]
    have eq : (∑ x, C.weight μ x*(if ¬Disjoint S (C.region x) then ‖D.piece S-E.piece S‖ else 0)) =
        (∑ x, if Disjoint S (C.region x) then 0 else C.weight μ x)*‖D.piece S-E.piece S‖ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      by_cases dis : Disjoint S (C.region x) <;> simp [dis]
    rw [eq]
    exact (mul_le_mul_of_nonneg_right (touch_sum bound S) (norm_nonneg _)).trans_eq (by ring)
  · simp [short]

/-- Weighted mass of the source secant on its original labels, before
combining equal supports or discarding the order weights. -/
def gradedSourceResponse (V U : Interaction L ι) (tag : ι → ℝ) (μ η : ℝ) : ℝ :=
  ∑ x, Real.exp (μ*(V.region x).card)*Real.exp (η*tag x)*‖V.term x-U.term x‖

/-- Regrouping at the next scale and assigning its canonical resummed tag
recovers the order-weighted secant from field responses at two spatial radii. -/
theorem gradedSourceResponse_bySupport (V : Interaction L κ) (U : Interaction L χ)
    (p s μ η : ℝ) :
    gradedSourceResponse V.bySupport U.bySupport (fun S => max p (S.card/s)) μ η ≤
      Real.exp (η*p)*responseMass μ V U + responseMass (μ+η/s) V U := by
  simp only [gradedSourceResponse,responseMass,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S _
  change Real.exp (μ*S.card)*Real.exp (η*max p (S.card/s))*‖V.piece S-U.piece S‖ ≤ _
  rcases le_total p ((S.card:ℝ)/s) with h|h
  · rw [max_eq_right h,← Real.exp_add,show μ*S.card+η*(S.card/s)=(μ+η/s)*S.card by ring]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]
    calc
      _ = Real.exp (η*p)*(Real.exp (μ*S.card)*‖V.piece S-U.piece S‖) := by ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

/-- Sum local generator secants over the physical source supports. The first
coefficient multiplies the source response; the second multiplies the
diagonal response with its single-overlap counting cost. -/
theorem graded_response_of_local_secants (D : Interaction L κ) (E : Interaction L χ)
    (V U A B : Interaction L ι)
    (center : ι → Fin L) (r : ι → ℕ) (d : ℕ) (tag : ι → ℝ) {μ η p s b u v : ℝ}
    (hm : 0≤μ) (hv : 0≤v) (budget : DegreeBudget U tag p s μ (2*η) b)
    (vr : ∀ x, V.region x=ball (center x) (r x)) (ur : U.region=V.region)
    (ar : ∀ x, A.region x=ball (center x) (r x+d)) (br : B.region=A.region)
    (bounds : ∀ x, ‖A.term x-B.term x‖ ≤ u*Real.exp (η*tag x)*‖V.term x-U.term x‖+
      v*(Real.exp (η*tag x))^2*‖U.term x‖*(∑ S : Region L, if S.card < d ∧ ¬Disjoint S (U.region x)
        then ‖D.piece S-E.piece S‖ else 0)) :
    responseMass μ A B ≤ Real.exp (μ*(2*d))*
      (u*gradedSourceResponse V U tag μ η + v*b*shortDiagonalResponse D E d) := by
  classical
  let q x := Real.exp (η*tag x)
  let C : Interaction L ι := ⟨U.region, fun x => ((q x^2 : ℝ) : ℂ) • U.term x,
    fun x j hj P => (U.supported x j hj P).smul_right _⟩
  have cwt x : C.weight μ x = Real.exp (μ*(V.region x).card)*q x^2*‖U.term x‖ := by
    simp only [C,weight,ur,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (q x)),mul_assoc]
  have cbd : C.Bounded μ b := by
    intro j
    refine le_trans ?_ (budget.mass j)
    apply Finset.sum_le_sum
    intro x _
    change (if j ∈ U.region x then C.weight μ x else 0) ≤ _
    rw [cwt]
    by_cases hj : j∈U.region x
    · simp only [hj,ite_true]
      simp only [weight,ur,q,show 2*η*tag x=η*tag x+η*tag x by ring,Real.exp_add]
      ring_nf
      rfl
    · simp [hj]
  let fee x := ∑ S : Region L, if S.card<d ∧ ¬Disjoint S (C.region x) then ‖D.piece S-E.piece S‖ else 0
  let source x := Real.exp (μ*(V.region x).card)*q x*‖V.term x-U.term x‖
  let K := Real.exp (μ*(2*d))
  have step x : Real.exp (μ*(A.region x).card)*‖A.term x-B.term x‖ ≤
      K*(u*source x+v*(C.weight μ x*fee x)) := by
    have price := bounds x
    have card : ((A.region x).card : ℝ) ≤ (V.region x).card+2*d := by
      rw [ar,vr]
      exact_mod_cast ball_collar_card (center x) (r x) d
    have wx := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left card hm)
    rw [mul_add,Real.exp_add] at wx
    refine (mul_le_mul wx price (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [cwt]
    dsimp only [source,K]
    ring
  have reg := br.symm
  have grouped : responseMass μ A B ≤ ∑ x, Real.exp (μ*(A.region x).card)*‖A.term x-B.term x‖ := by
    simpa only [responseMass,← piece_difference A B reg,weight,difference] using sum_piece_weight (difference A B reg) μ
  have sumStep := grouped.trans (Finset.sum_le_sum fun x _ => step x)
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at sumStep
  refine sumStep.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Real.exp_pos _).le)
  exact (mul_le_mul_of_nonneg_left (sum_touch_response C cbd D E d) hv).trans_eq (by ring)

/-- Response of the very generators chosen by `graded_transition_generator`.
One degree fee enters the source secant and two enter the source amplitude
budget. Both endpoints use the same source labels and collar cutoff. -/
theorem graded_generator_response (D : Interaction L κ) (E : Interaction L χ)
    (V U A B : Interaction L ι) (di : D.Intervals) (ei : E.Intervals)
    (center : ι → Fin L) (r : ι → ℕ) (d : ℕ) (tag : ι → ℝ) {μ η h p s b : ℝ}
    (hm : 0≤μ) (hh : 0<h) (budget : DegreeBudget U tag p s μ (2*η) b)
    (vr : ∀ x, V.region x=ball (center x) (r x)) (ur : U.region=V.region)
    (ar : ∀ x, A.region x=ball (center x) (r x+d)) (br : B.region=A.region)
    (atx : ∀ x, A.term x=swGenerator (D.short d).energy (V.term x))
    (bty : ∀ x, B.term x=swGenerator (E.short d).energy (U.term x))
    (px : ∀ x, V.term x≠0 → LocalTransitionPass (D.short d)
      (ball (center x) (r x)) (ball (center x) (r x+d)) (h*Real.exp (-η*tag x)) 0)
    (py : ∀ x, U.term x≠0 → LocalTransitionPass (E.short d)
      (ball (center x) (r x)) (ball (center x) (r x+d)) (h*Real.exp (-η*tag x)) 0) :
    responseMass μ A B ≤ Real.exp (μ*(2*d))*
      ((2/h)*gradedSourceResponse V U tag μ η + (4/h^2)*b*shortDiagonalResponse D E d) := by
  classical
  apply graded_response_of_local_secants D E V U A B center r d tag hm (by positivity) budget vr ur ar br
  intro x
  let q x := Real.exp (η*tag x)
  let fee x := ∑ S : Region L, if S.card<d ∧ ¬Disjoint S (U.region x) then ‖D.piece S-E.piece S‖ else 0
  change ‖A.term x-B.term x‖ ≤ (2/h)*q x*‖V.term x-U.term x‖+(4/h^2)*q x^2*‖U.term x‖*fee x
  have ureg : U.region x=ball (center x) (r x) := by rw [ur,vr]
  have z (e : Config L → ℝ) : swGenerator e 0=0 := by ext u v; simp [swGenerator]
  have base {α : Type} [Fintype α] {T : Op L} (sup : MFI.SupportedOn (ball (center x) (r x)) T)
      (H : Interaction L α) (ints : H.Intervals)
      (pass : LocalTransitionPass (H.short d) (ball (center x) (r x)) (ball (center x) (r x+d))
        (h*Real.exp (-η*tag x)) 0) : ‖swGenerator (H.short d).energy T‖≤(2/h)*q x*‖T‖ := by
    have v := graded_generator_term_secant H H ints ints (center x) (r x) d T 0 sup
      (fun _ _ _ => Commute.zero_right _) (mul_pos hh (Real.exp_pos _)) pass pass
    simpa [z,q,neg_mul,Real.exp_neg,div_mul_eq_div_div] using v
  by_cases vx : V.term x=0
  · by_cases uy : U.term x=0
    · simp [atx,bty,vx,uy,z]
    · have nrm := base (ureg ▸ U.supported x) E ei (py x uy)
      simp only [atx,bty,vx,z,zero_sub,norm_neg]
      refine nrm.trans (le_add_of_nonneg_right ?_)
      have nn : 0≤fee x := Finset.sum_nonneg fun S _ => by split_ifs <;> positivity
      positivity
  by_cases uy : U.term x=0
  · simpa [atx,bty,uy,z] using base ((vr x) ▸ V.supported x) D di (px x vx)
  · have t := graded_generator_term_secant D E di ei (center x) (r x) d (V.term x) (U.term x)
      ((vr x) ▸ V.supported x) (ureg ▸ U.supported x) (mul_pos hh (Real.exp_pos _)) (px x vx) (py x uy)
    rw [atx,bty]
    refine t.trans_eq ?_
    simp only [fee,ureg,q,neg_mul,Real.exp_neg]
    field_simp

end BoundedMBL.Interaction
