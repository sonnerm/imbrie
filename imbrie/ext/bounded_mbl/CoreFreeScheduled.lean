import imbrie.ext.bounded_mbl.DegreeBudget
import imbrie.ext.bounded_mbl.CanonicalSecondRotation

/-! # A graded core-free rotation from local dressed transition tests -/

open MBL Matrix NormedSpace MBL.Imbrie
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL.Interaction

variable {L : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The comparison uses the full dressed energies on local configurations with
a fixed exterior. The short-diagonal truncation fee is displayed explicitly. -/
def LocalTransitionPass (D : Interaction L κ) (F W : Finset (Fin L)) (h fee : ℝ) : Prop :=
  ∀ s t : Config L, s ≠ t → (∀ j ∉ F, s j=t j) →
    (∀ j ∉ W, s j=0) → (∀ j ∉ W, t j=0) → h+fee ≤ |D.energy s-D.energy t|

/-- A transition test paid on the finite collar suffices for every spectator
configuration in the actual homological equation. -/
theorem LocalTransitionPass.short_gap {D : Interaction L κ} (ints : D.Intervals)
    (i : Fin L) (r d : ℕ) {M B h : ℝ} (hM : 0≤M) (bd : D.Bounded M B)
    (test : LocalTransitionPass D (ball i r) (ball i (r+d)) h
      (2*((ball i r).card*(Real.exp (-M*d)*B)))) {s t : Config L} (ne : s≠t)
    (out : ∀ j ∉ ball i r, s j=t j) : h ≤ |(D.short d).energy s-(D.short d).energy t| := by
  let F := ball i r
  let W := ball i (r+d)
  let fix (s : Config L) := splice W s 0
  have sub : F ⊆ W := by intro j hj; simp [F,W,ball] at hj ⊢; omega
  have ext0 (u : Config L) (j : Fin L) (hj : j ∉ W) : fix u j=0 := by simp [fix,splice,hj]
  have agree (j : Fin L) (hj : j∉F) : fix s j=fix t j := by
    by_cases inside : j∈W <;> simp [fix,splice,inside,out j hj]
  have sep : fix s ≠ fix t := by
    intro eq
    apply ne
    funext j
    by_cases hj : j∈F
    · simpa [fix,splice,sub hj] using congrFun eq j
    · exact out j hj
  have full := test (fix s) (fix t) sep agree (ext0 _) (ext0 _)
  have short := Interaction.short_gap hM bd d agree
  rw [D.short_local ints i r d s t out 0]
  change h ≤ |(D.short d).energy (fix s)-(D.short d).energy (fix t)|
  change h+2*(F.card*(Real.exp (-M*d)*B)) ≤ _ at full
  linarith only [full,short]

/-- A full-diagonal test with the tail fee implies the short-diagonal test
actually used by the rotation. The short test is also usable on its own. -/
theorem LocalTransitionPass.to_short {D : Interaction L κ} (ints : D.Intervals)
    (i : Fin L) (r d : ℕ) {M B h : ℝ} (hM : 0≤M) (bd : D.Bounded M B)
    (test : LocalTransitionPass D (ball i r) (ball i (r+d)) h
      (2*((ball i r).card*(Real.exp (-M*d)*B)))) :
    LocalTransitionPass (D.short d) (ball i r) (ball i (r+d)) h 0 := by
  intro s t ne out _ _
  simpa using test.short_gap ints i r d hM bd ne out

/-- Multiply individual terms by their analytic order weight. -/
private def orderWeighted (V : Interaction L ι) (tag : ι → ℝ) (θ : ℝ) : Interaction L ι where
  region := V.region
  term x := (Real.exp (θ*tag x) : ℂ) • V.term x
  supported x j hj P := (V.supported x j hj P).smul_right _

omit [Fintype ι] in
private theorem orderWeighted_norm (V : Interaction L ι) (tag : ι → ℝ) (θ : ℝ) (x : ι) :
    ‖(orderWeighted V tag θ).term x‖ = Real.exp (θ*tag x)*‖V.term x‖ := by
  simp only [orderWeighted,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

private theorem orderWeighted_bound (V : Interaction L ι) (tag : ι → ℝ) (θ μ b : ℝ) :
    (orderWeighted V tag θ).Bounded μ b ↔
    ∀ i, (∑ x, if i ∈ V.region x then Real.exp (θ*tag x)*V.weight μ x else 0)≤b := by
  simp only [Bounded,weight,orderWeighted_norm,mul_left_comm]
  rfl

/-- The two estimates used to assemble the collared generator. A gap on
a zero matrix entry is never needed for the homological equation. -/
structure TransitionInverseEstimate (e : Config L → ℝ) (V : Op L) (g K : ℝ) : Prop where
  active : ∀ s t, V s t ≠ 0 → g ≤ |e s-e t|
  bound : ‖swGenerator e V‖ ≤ (K/g)*‖V‖

theorem TransitionInverseEstimate.cancel {e : Config L → ℝ} {V : Op L} {g K : ℝ}
    (est : TransitionInverseEstimate e V g K) (hg : 0<g) :
    let D := diagonal (fun s => (e s : ℂ))
    swGenerator e V*D-D*swGenerator e V= -V := by
  ext s t
  simp only [Matrix.sub_apply,mul_diagonal,diagonal_mul,swGenerator,Matrix.of_apply,Matrix.neg_apply]
  by_cases z : V s t=0
  · simp [z]
  have ne : e s-e t ≠0 := fun eq => by simpa [eq] using hg.trans_le (est.active s t z)
  push_cast
  field_simp [show (e s : ℂ)-e t≠0 by exact_mod_cast ne]
  ring

/-- For wholly separated sectors, retain the sharper sector inverse. -/
theorem LocalTransitionPass.inverseEstimate {D : Interaction L κ} (ints : D.Intervals)
    (i : Fin L) (r d : ℕ) {g : ℝ} (hg : 0<g)
    (pass : LocalTransitionPass (D.short d) (ball i r) (ball i (r+d)) g 0)
    {V : Op L} (support : MFI.SupportedOn (ball i r) V) (off : V.diag=0) :
    TransitionInverseEstimate (D.short d).energy V g 2 := by
  let F := ball i r
  let W := ball i (r+d)
  let label (u : Config L) := fun j : {j // j ∉ F} => u j
  have inc : F ⊆ W := by intro j hj; simp [F,W,ball] at hj ⊢; omega
  have outside {u v : Config L} (same : label u=label v) (j : Fin L) (hj : j∉F) :
      u j=v j := congrFun same ⟨j,hj⟩
  have sector (u v : Config L) (diff : label u≠label v) : V u v=0 := by
    by_contra nz
    apply diff
    funext j
    by_contra neq
    exact nz (HeavyTail.apply_eq_zero_of_commute_z _ j.val (support _ j.property (pauli 2)).symm u v neq)
  have sep (u v : Config L) (ne : u≠v) (same : label u=label v) :
      g ≤ |(D.short d).energy u-(D.short d).energy v| := by
    let fix (s : Config L) := splice W s 0
    have diff : fix u≠fix v := by
      intro eq
      apply ne
      funext a
      by_cases ha : a∈F
      · simpa [fix,splice,inc ha] using congrFun eq a
      · exact outside same a ha
    have out (a : Fin L) (ha : a∉F) : fix u a=fix v a := by
      by_cases mem : a∈W <;> simp [fix,splice,mem,outside same a ha]
    have ext0 (s : Config L) (a : Fin L) (ha : a∉W) : fix s a=0 := by simp [fix,splice,ha]
    have test := pass (fix u) (fix v) diff out (ext0 _) (ext0 _)
    rw [D.short_local ints i r d u v (outside same) 0]
    simpa only [add_zero] using test
  refine ⟨?_,swGenerator_bound label _ V sector hg sep⟩
  intro u v nz
  exact sep u v (fun e => by subst v; exact nz (congrFun off u))
    (by by_contra diff; exact nz (sector u v diff))

/-- A degree-dependent denominator spends exactly its exponent from the
activity radius. The geometric estimate is imposed only on the collared
supports of nonzero source terms. -/
theorem graded_generator_of_inverse_estimate (D : Interaction L κ) (V : Interaction L ι)
    (diag : D.RealDiagonal) (ints : D.Intervals) (center : ι → Fin L) (r : ι → ℕ) (d : ℕ)
    (core : ∀ x, V.region x = ball (center x) (r x))
    (herm : ∀ x, (V.term x).IsHermitian)
    (tag : ι → ℝ) {K p s μ θ η b h : ℝ} (hK : 0≤K) (hm : 0≤μ) (hb : 0≤b) (hh : 0<h)
    (budget : DegreeBudget V tag p s μ (θ+η) b)
    (cap : ∀ x, V.term x≠0 → ((ball (center x) (r x+d)).card : ℝ) ≤ s*tag x)
    (test : ∀ x, V.term x≠0 → TransitionInverseEstimate (D.short d).energy (V.term x) (h*Real.exp (-η*tag x)) K) :
    let G := D.short d
    let a := ((K/h)*Real.exp (μ*(2*d)))*((2*d+1 : ℕ)*b)
    ∃ A : Interaction L ι, (∀ x, A.region x=ball (center x) (r x+d)) ∧
      star A.total= -A.total ∧ A.total*G.total-G.total*A.total= -V.total ∧
      (∀ x, ‖A.term x‖≤(K/h)*Real.exp (η*tag x)*‖V.term x‖) ∧ DegreeBudget A tag p s μ θ a ∧
      (∀ x, A.term x=swGenerator G.energy (V.term x)) := by
  intro G a
  let term (x : ι) := swGenerator G.energy (V.term x)
  have step (x : ι) : let S := term x
      MFI.SupportedOn (ball (center x) (r x+d)) S ∧
      star S= -S ∧ ‖S‖≤(K/h)*Real.exp (η*tag x)*‖V.term x‖ ∧ S*G.total-G.total*S= -V.term x := by
    let W := ball (center x) (r x+d)
    by_cases z : V.term x=0
    · have zero : term x=0 := by ext u v; simp [term,swGenerator,z]
      dsimp only
      rw [zero,z]
      exact ⟨fun _ _ _ => Commute.zero_right _,by simp,by simp,by simp⟩
    have inc : V.region x ⊆ ball (center x) (r x+d) := by
      intro j hj; simp [core,ball] at hj ⊢; omega
    have flip : FlipsIn (V.region x) (V.term x) := by
      rintro u v ⟨j,hj,neq⟩
      exact HeavyTail.apply_eq_zero_of_commute_z _ j (V.supported x j hj (pauli 2)).symm u v neq
    have loc : LocalEnergyDifferences G.energy (V.region x) (ball (center x) (r x+d)) := by
      simpa [G,core] using D.short_local ints (center x) (r x) d
    have out {u v : Config L} (nz : V.term x u v≠0) (j : Fin L) (hj : j∉V.region x) : u j=v j := by
      by_contra neq
      exact nz (flip u v ⟨j,hj,neq⟩)
    have frozen : term x=swGenerator (fun u => G.energy (splice W u 0)) (V.term x) := by
      ext u v
      by_cases zero : V.term x u v=0
      · simp [term,swGenerator,zero]
      · simp only [term,swGenerator,Matrix.of_apply,loc u v (out zero) 0,W]
    have eq : G.total=diagonal (fun s => (G.energy s : ℂ)) := (diag.select _).total_eq
    have price : K/(h*Real.exp (-η*tag x)) = (K/h)*Real.exp (η*tag x) := by
      rw [neg_mul,Real.exp_neg]; field_simp
    exact ⟨frozen ▸ swGenerator_frozen_support W G.energy ((V.supported x).mono inc),
      swGenerator_skew G.energy (herm x),by simpa only [price] using (test x z).bound,
      by simpa only [eq] using (test x z).cancel (mul_pos hh (Real.exp_pos _))⟩
  have supp x := (step x).1
  have sk x := (step x).2.1
  have amp x := (step x).2.2.1
  have cancel x := (step x).2.2.2
  let A : Interaction L ι := ⟨fun x => ball (center x) (r x+d),term,supp⟩
  have src (x) (nz : A.term x ≠0) : V.term x ≠0 := by
    intro z
    have n := amp x
    rw [z,norm_zero,mul_zero] at n
    exact nz (norm_le_zero_iff.mp n)
  refine ⟨A,fun _ => rfl,?_,?_,amp,⟨fun x nz => budget.floor x (src x nz),
    fun x nz => cap x (src x nz),?_⟩,fun _ => rfl⟩
  · change star (∑ x, term x) = -∑ x, term x
    simp only [star_sum,sk,Finset.sum_neg_distrib]
  · change (∑ x,term x)*G.total-G.total*(∑ x,term x) = -∑ x,V.term x
    rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    simp only [cancel,Finset.sum_neg_distrib]
  · apply (orderWeighted_bound A tag θ μ a).mp
    apply bounded_collar (V := orderWeighted V tag (θ+η)) center r d core (fun _ => rfl)
      hm hb (by positivity) ((orderWeighted_bound ..).mpr budget.mass)
    intro x
    rw [orderWeighted_norm,orderWeighted_norm]
    refine (mul_le_mul_of_nonneg_left (amp x) (Real.exp_pos _).le).trans_eq ?_
    rw [add_mul,Real.exp_add]
    ring


/-- Canonical graded elimination with the sector multiplier constant two. -/
theorem graded_transition_generator (D : Interaction L κ) (V : Interaction L ι)
    (diag : D.RealDiagonal) (ints : D.Intervals) (center : ι → Fin L) (r : ι → ℕ) (d : ℕ)
    (core : ∀ x, V.region x = ball (center x) (r x))
    (herm : ∀ x, (V.term x).IsHermitian) (off : ∀ x, (V.term x).diag=0)
    (tag : ι → ℝ) {p s μ θ η b h : ℝ} (hm : 0≤μ) (hb : 0≤b) (hh : 0<h)
    (budget : DegreeBudget V tag p s μ (θ+η) b)
    (cap : ∀ x, V.term x≠0 → ((ball (center x) (r x+d)).card : ℝ) ≤ s*tag x)
    (test : ∀ x, V.term x≠0 → LocalTransitionPass (D.short d) (ball (center x) (r x))
      (ball (center x) (r x+d)) (h*Real.exp (-η*tag x)) 0) :
    let G := D.short d
    let a := ((2/h)*Real.exp (μ*(2*d)))*((2*d+1 : ℕ)*b)
    ∃ A : Interaction L ι, (∀ x, A.region x=ball (center x) (r x+d)) ∧
      star A.total= -A.total ∧ A.total*G.total-G.total*A.total= -V.total ∧
      (∀ x, ‖A.term x‖≤(2/h)*Real.exp (η*tag x)*‖V.term x‖) ∧ DegreeBudget A tag p s μ θ a ∧
      (∀ x, A.term x=swGenerator G.energy (V.term x)) := by
  apply graded_generator_of_inverse_estimate D V diag ints center r d core herm tag (K:=2)
    (by norm_num) hm hb hh budget cap
  intro x nz
  exact (test x nz).inverseEstimate ints (center x) (r x) d (mul_pos hh (Real.exp_pos _))
    (core x ▸ V.supported x) (off x)

theorem DegreeBudget.relax {V : Interaction L ι} {tag : ι → ℝ} {p p' s μ θ θ' b : ℝ}
    (v : DegreeBudget V tag p s μ θ b) (hp : 0≤p) (low : p'≤p) (room : θ'≤θ) :
    DegreeBudget V tag p' s μ θ' b := by
  refine ⟨fun x nz => low.trans (v.floor x nz),v.range,fun i => (Finset.sum_le_sum ?_).trans (v.mass i)⟩
  intro x _
  by_cases hit : i∈V.region x
  · simp only [hit,ite_true]
    by_cases z : V.term x=0
    · simp [weight,z]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right room (hp.trans (v.floor x z)))) (weight_nonneg ..)
  · simp [hit]

theorem DegreeBudget.append {V : Interaction L ι} {E : Interaction L κ} {tag : ι → ℝ} {key : κ → ℝ}
    {p s μ θ b e : ℝ} (v : DegreeBudget V tag p s μ θ b) (t : DegreeBudget E key p s μ θ e) :
    DegreeBudget (V.append E) (Sum.elim tag key) p s μ θ (b+e) := by
  constructor
  · rintro (x|x) nz
    · exact v.floor x nz
    · exact t.floor x nz
  · rintro (x|x) nz
    · exact v.range x nz
    · exact t.range x nz
  · intro i
    rw [Fintype.sum_sum_type]
    exact add_le_add (v.mass i) (t.mass i)

private theorem cutoff_one {c : ℕ → ℝ} (z : c 0=0) : fromOrder 1 c = c := by
  funext n
  cases n <;> simp [fromOrder,z]

/-- Rotate the physical Hamiltonian at any stage whose passing short terms
and deferred terms carry the stated order budgets. The output keeps the long
diagonal in the deferred input, alongside any other deferred interactions. -/
theorem graded_step_of_inverse_estimate {χ : Type} [Fintype χ] (D : Interaction L κ)
    (V : Interaction L ι) (E : Interaction L χ) (diag : D.RealDiagonal) (ints : D.Intervals)
    (center : ι → Fin L) (r : ι → ℕ) (d : ℕ) (core : ∀ x, V.region x=ball (center x) (r x))
    (herm : ∀ x, (V.term x).IsHermitian)
    (tag : ι → ℝ) (key : χ → ℝ) {K p s μ θ θ' η b e h ℓ : ℝ} (hK : 0≤K)
    (hp : 0≤p) (hs : 0<s) (hm : 0≤μ) (ht : 0≤θ') (hη : 0≤η)
    (hb : 0≤b) (he : 0≤e) (hh : 0<h) (hℓ : 0<ℓ) (room : θ'+ℓ*s≤θ)
    (vb : DegreeBudget V tag p s μ (θ+η) b) (eb : DegreeBudget E key (2*p) s μ θ e)
    (ei : E.Intervals) (ene : ∀ j, (E.region j).Nonempty)
    (cap : ∀ x, V.term x≠0 → ((ball (center x) (r x+d)).card : ℝ) ≤ s*tag x)
    (test : ∀ x, V.term x≠0 → TransitionInverseEstimate (D.short d).energy (V.term x) (h*Real.exp (-η*tag x)) K)
    (J Δ : ℝ) (ω : Disorder) (o : ℕ) (U : unitaryGroup (Config L) ℂ)
    (form : inEigenbasis U (boxHam J Δ ω o L) = (D.short d).total+V.total+E.total) :
    let a := ((K/h)*Real.exp (μ*(2*d)))*((2*d+1 : ℕ)*b)
    let q := 4*Real.exp 1*a/ℓ
    q<1 → ∃ (A : Interaction L ι) (S : unitaryGroup (Config L) ℂ)
      (R : Interaction L (χ ⊕ (Finset (Fin L) ⊕ Finset (Fin L)))) (key' : (χ ⊕ (Finset (Fin L) ⊕ Finset (Fin L))) → ℝ),
      S.val=exp A.total ∧ DegreeBudget A tag p s μ θ a ∧
      inEigenbasis (S*U) (boxHam J Δ ω o L)=(D.short d).total+R.total ∧ R.Intervals ∧
      DegreeBudget R key' (2*p) s μ θ' (e+(2*(b*q/(1-q))+2*(e*q/(1-q)))) ∧
      (∀ x, A.term x=swGenerator (D.short d).energy (V.term x)) ∧
      (∀ x, A.region x=ball (center x) (r x+d)) ∧
      R=E.append ((lieTail A V elimCoeff).append (lieTail A E transportCoeff)) := by
  intro a q small
  obtain ⟨A,reg,sk,can,_,ab,canonical⟩ := graded_generator_of_inverse_estimate D V diag ints center r d core herm tag hK
    hm hb hh vb cap test
  have ai := intervals_of_balls center (fun x => r x+d) reg
  have vi := intervals_of_balls center r core
  have ne (j) : (V.region j).Nonempty := ⟨center j,by simp [core,ball]⟩
  have v := vb.relax hp le_rfl (show θ≤θ+η by linarith)
  have ha : 0≤a := by dsimp [a]; positivity
  have rp : 0≤2*p := by positivity
  have room0 : 0+ℓ*s≤θ := by linarith only [room,ht]
  have θle : θ'≤θ := by linarith only [room,mul_nonneg hℓ.le hs.le]
  have lift {ξ : Type} [Fintype ξ] {P : Interaction L ξ} {f : ξ → ℝ} {m c : ℝ}
      (w : DegreeBudget P f m s μ θ c) (h : 0 ≤ m) : P.Bounded (μ+ℓ) c := by
    simpa using w.withdraw h (η:=0) le_rfl hℓ.le room0
  have price : 4*Real.exp 1*a/(μ+ℓ-μ)<1 := by simpa [q] using small
  have e0 : elimCoeff 0=0 := by norm_num [elimCoeff]
  have t0 : transportCoeff 0=0 := by simp [transportCoeff]
  have el := lieTail_cert A V elimCoeff e0 elimCoeff_bounds ne ai vi hm
    (show μ<μ+ℓ by linarith) ha hb (lift ab hp) (lift v hp) price
  have tr := lieTail_cert A E transportCoeff t0 transportCoeff_bounds ene ai ei hm
    (show μ<μ+ℓ by linarith) ha he (lift ab hp) (lift eb rp) price
  have outV := ab.lieTail v hp hp hs hm ht hℓ ha hb room 1 elimCoeff elimCoeff_bounds ne small
  have outE := ab.lieTail eb hp rp hs hm ht hℓ ha he room 1 transportCoeff transportCoeff_bounds ene small
  simp only [cutoff_one e0,Nat.cast_one,one_mul,pow_one,← two_mul] at outV
  simp only [cutoff_one t0,Nat.cast_one,one_mul,pow_one] at outE
  have remain := (eb.relax rp le_rfl θle).append
    (outV.append (outE.relax (by positivity) (by linarith only [hp]) le_rfl))
  let S : unitaryGroup (Config L) ℂ := ⟨exp A.total, by
    let inv := invertibleExpOfMemBall (𝕂 := ℂ) (x := A.total)
      (by rw [expSeries_radius_eq_top]; exact edist_lt_top ..)
    change exp A.total ∈ unitary (Op L)
    rw [Unitary.mem_iff,star_exp,sk]
    exact ⟨inv.invOf_mul_self,inv.mul_invOf_self⟩⟩
  refine ⟨A,S,_,_,rfl,ab,?_,intervals_append ei (intervals_append el.1 tr.1),remain,canonical,reg,rfl⟩
  rw [show inEigenbasis (S*U) (boxHam J Δ ω o L)=inEigenbasis S (inEigenbasis U (boxHam J Δ ω o L)) by
    simp [inEigenbasis,mul_assoc],form,append_total,append_total]
  change exp A.total*(_+E.total)*star (exp A.total)=_
  rw [star_exp,sk,mul_add,add_mul,rotated_pass A V _ can el.2.2.1,rotated_kept A E tr.2.2.1]
  abel

/-- Exact physical graded rotation for wholly separated sectors. -/
theorem graded_transition_step {χ : Type} [Fintype χ] (D : Interaction L κ)
    (V : Interaction L ι) (E : Interaction L χ) (diag : D.RealDiagonal) (ints : D.Intervals)
    (center : ι → Fin L) (r : ι → ℕ) (d : ℕ) (core : ∀ x, V.region x=ball (center x) (r x))
    (herm : ∀ x, (V.term x).IsHermitian) (off : ∀ x, (V.term x).diag=0)
    (tag : ι → ℝ) (key : χ → ℝ) {p s μ θ θ' η b e h ℓ : ℝ}
    (hp : 0≤p) (hs : 0<s) (hm : 0≤μ) (ht : 0≤θ') (hη : 0≤η)
    (hb : 0≤b) (he : 0≤e) (hh : 0<h) (hℓ : 0<ℓ) (room : θ'+ℓ*s≤θ)
    (vb : DegreeBudget V tag p s μ (θ+η) b) (eb : DegreeBudget E key (2*p) s μ θ e)
    (ei : E.Intervals) (ene : ∀ j, (E.region j).Nonempty)
    (cap : ∀ x, V.term x≠0 → ((ball (center x) (r x+d)).card : ℝ) ≤ s*tag x)
    (test : ∀ x, V.term x≠0 → LocalTransitionPass (D.short d) (ball (center x) (r x))
      (ball (center x) (r x+d)) (h*Real.exp (-η*tag x)) 0)
    (J Δ : ℝ) (ω : Disorder) (o : ℕ) (U : unitaryGroup (Config L) ℂ)
    (form : inEigenbasis U (boxHam J Δ ω o L) = (D.short d).total+V.total+E.total) :
    let a := ((2/h)*Real.exp (μ*(2*d)))*((2*d+1 : ℕ)*b)
    let q := 4*Real.exp 1*a/ℓ
    q<1 → ∃ (A : Interaction L ι) (S : unitaryGroup (Config L) ℂ)
      (R : Interaction L (χ ⊕ (Finset (Fin L) ⊕ Finset (Fin L)))) (key' : (χ ⊕ (Finset (Fin L) ⊕ Finset (Fin L))) → ℝ),
      S.val=exp A.total ∧ DegreeBudget A tag p s μ θ a ∧
      inEigenbasis (S*U) (boxHam J Δ ω o L)=(D.short d).total+R.total ∧ R.Intervals ∧
      DegreeBudget R key' (2*p) s μ θ' (e+(2*(b*q/(1-q))+2*(e*q/(1-q)))) ∧
      (∀ x, A.term x=swGenerator (D.short d).energy (V.term x)) ∧
      (∀ x, A.region x=ball (center x) (r x+d)) ∧
      R=E.append ((lieTail A V elimCoeff).append (lieTail A E transportCoeff)) := by
  apply graded_step_of_inverse_estimate D V E diag ints center r d core herm tag key (K:=2)
    (by norm_num) hp hs hm ht hη hb he hh hℓ room vb eb ei ene cap _ J Δ ω o U form
  intro x nz
  exact (test x nz).inverseEstimate ints (center x) (r x) d (mul_pos hh (Real.exp_pos _))
    (core x ▸ V.supported x) (off x)

end BoundedMBL.Interaction
