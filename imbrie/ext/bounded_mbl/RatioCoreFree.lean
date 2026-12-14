import imbrie.ext.bounded_mbl.CoreFreeScheduled
import imbrie.ext.bounded_mbl.RatioOperator

/-! # A physical core-free graded transition from summable ratio costs -/

open MBL Matrix NormedSpace MBL.Imbrie
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.Interaction
variable {L : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The active-pole condition enforces the homological identity. The norm
budget is absolute, so the term can have a large relative inverse norm. -/
structure RatioTermBound (e : Config L → ℝ) (V : Op L) (m : ℝ) : Prop where
  zero : ∀ s t, e s=e t → V s t=0
  norm : ‖swGenerator e V‖ ≤ m

theorem RatioTermBound.of_rows (e : Config L → ℝ) (V : Op L) (herm : V.IsHermitian)
    (q : Config L → Config L → ℝ) (p : Config L → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hq : ∀ s t,0 ≤ q s t) (hp : ∀ s,0<p s)
    (pass : ∀ s t, ‖V s t‖ ≤ q s t*|e s-e t|)
    (rows : ∀ s, (∑ t,q s t*p t) ≤ m*p s) : RatioTermBound e V m := by
  constructor
  · intro s t eq; exact norm_le_zero_iff.mp (by simpa [eq] using pass s t)
  · apply swGenerator_ratio_rows e V herm p hp hm
    intro s; apply le_trans _ (rows s); apply Finset.sum_le_sum; intro t _
    apply mul_le_mul_of_nonneg_right _ (hp t).le
    by_cases eq : e s=e t
    · simpa [eq] using hq s t
    · exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr eq))).mpr (pass s t)

/-- A bare ratio bound and a degree-to-support cap provide a per-term cost. -/
theorem RatioTermBound.of_degree (S : Finset (Fin L)) (e : Config L → ℝ) (V : Op L)
    (herm : V.IsHermitian) (loc : MFI.SupportedOn S V) (u d : ℕ) (cap : S.card ≤ u*d)
    {ρ : ℝ} (hr : 0 ≤ ρ) (pass : ∀ s t, ‖V s t‖ ≤ ρ^d*|e s-e t|) :
    RatioTermBound e V (((2:ℝ)^u*ρ)^d) :=
  ⟨fun s t eq => norm_le_zero_iff.mp (by simpa [eq] using pass s t),
   supported_degree_ratio_norm S e V herm loc u d cap hr pass⟩

private theorem RatioTermBound.cancel {e : Config L → ℝ} {V : Op L} {m : ℝ} (cert : RatioTermBound e V m) :
    let D := diagonal (fun s => (e s : ℂ))
    swGenerator e V*D-D*swGenerator e V= -V := by
  ext s t
  simp only [Matrix.sub_apply,mul_diagonal,diagonal_mul,swGenerator,Matrix.of_apply,Matrix.neg_apply]
  by_cases eq : e s=e t
  · simp [cert.zero s t eq]
  · push_cast
    field_simp [show (e s : ℂ)-e t≠0 by exact_mod_cast sub_ne_zero.mpr eq]
    ring

/-- The sole sum over physical term labels is explicit in mass. It uses the
actual collared regions and the incoming degree weight. -/
theorem ratio_graded_generator (D : Interaction L κ) (V : Interaction L ι)
    (diag : D.RealDiagonal) (ints : D.Intervals) (center : ι → Fin L) (r : ι → ℕ) (d : ℕ)
    (core : ∀ x, V.region x=ball (center x) (r x)) (herm : ∀ x, (V.term x).IsHermitian)
    (tag m : ι → ℝ) {p s μ θ b a : ℝ} (vb : DegreeBudget V tag p s μ θ b)
    (cap : ∀ x, V.term x≠0 → ((ball (center x) (r x+d)).card : ℝ) ≤ s*tag x)
    (test : ∀ x, RatioTermBound (D.short d).energy (V.term x) (m x))
    (mass : ∀ i, (∑ x, if i∈ball (center x) (r x+d) then
      Real.exp (θ*tag x)*(Real.exp (μ*(ball (center x) (r x+d)).card)*m x) else 0) ≤ a) :
    let G := D.short d
    ∃ A : Interaction L ι, (∀ x, A.region x=ball (center x) (r x+d)) ∧
      star A.total= -A.total ∧ A.total*G.total-G.total*A.total= -V.total ∧
      DegreeBudget A tag p s μ θ a ∧ (∀ x, A.term x=swGenerator G.energy (V.term x)) := by
  intro G
  let term (x : ι) := swGenerator G.energy (V.term x)
  have supp (x) : MFI.SupportedOn (ball (center x) (r x+d)) (term x) := by
    let W := ball (center x) (r x+d)
    have inc : V.region x ⊆ W := by intro j hj; simp [core,W,ball] at hj ⊢; omega
    have out {u v : Config L} (nz : V.term x u v≠0) (j : Fin L) (hj : j∉V.region x) : u j=v j := by
      by_contra neq
      exact nz (HeavyTail.apply_eq_zero_of_commute_z _ j (V.supported x j hj (pauli 2)).symm u v neq)
    have loc : LocalEnergyDifferences G.energy (V.region x) W := by
      simpa [G,core,W] using D.short_local ints (center x) (r x) d
    have frozen : term x=swGenerator (fun u => G.energy (splice W u 0)) (V.term x) := by
      ext u v; by_cases z : V.term x u v=0
      · simp [term,swGenerator,z]
      · simp only [term,swGenerator,Matrix.of_apply,loc u v (out z) 0]
    exact frozen ▸ swGenerator_frozen_support W G.energy ((V.supported x).mono inc)
  let A : Interaction L ι := ⟨fun x => ball (center x) (r x+d),term,supp⟩
  have src (x) (nz : A.term x≠0) : V.term x≠0 := by
    intro z; apply nz; ext u v; simp [A,term,swGenerator,z]
  refine ⟨A,fun _ => rfl,?_,?_,⟨fun x nz => vb.floor x (src x nz),fun x nz => cap x (src x nz),?_⟩,fun _ => rfl⟩
  · change star (∑ x,term x)= -∑ x,term x
    simp only [star_sum,term,swGenerator_skew _ (herm _),Finset.sum_neg_distrib]
  · change (∑ x,term x)*G.total-G.total*(∑ x,term x)= -∑ x,V.term x
    rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro x _
    simpa only [show G.total=diagonal (fun s => (G.energy s:ℂ)) from (diag.select _).total_eq,term] using (test x).cancel
  · intro i; apply le_trans _ (mass i); apply Finset.sum_le_sum; intro x _
    change (if i∈ball (center x) (r x+d) then _ else _) ≤ _
    split_ifs
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (test x).norm (Real.exp_pos _).le) (Real.exp_pos _).le
    · rfl

private theorem cutoff_one {c : ℕ → ℝ} (z : c 0=0) : fromOrder 1 c=c := by
  funext n; cases n <;> simp [fromOrder,z]

/-- Exact graded rotation with no positive lower gap assumption. A summable
majorant for the ratios supplies the input activity a. The analytic degree
loss and the quadratic output threshold are those of the Lie series. -/
theorem ratio_graded_transition_step {χ : Type} [Fintype χ] (D : Interaction L κ)
    (V : Interaction L ι) (E : Interaction L χ) (diag : D.RealDiagonal) (ints : D.Intervals)
    (center : ι → Fin L) (r : ι → ℕ) (d : ℕ) (core : ∀ x, V.region x=ball (center x) (r x))
    (herm : ∀ x, (V.term x).IsHermitian) (tag m : ι → ℝ) (key : χ → ℝ)
    {p s μ θ θ' a b e ℓ : ℝ} (hp : 0 ≤ p) (hs : 0<s) (hm : 0 ≤ μ) (ht : 0 ≤ θ')
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hℓ : 0<ℓ) (room : θ'+ℓ*s ≤ θ)
    (vb : DegreeBudget V tag p s μ θ b) (eb : DegreeBudget E key (2*p) s μ θ e)
    (ei : E.Intervals) (ene : ∀ j, (E.region j).Nonempty)
    (cap : ∀ x, V.term x≠0 → ((ball (center x) (r x+d)).card : ℝ) ≤ s*tag x)
    (test : ∀ x, RatioTermBound (D.short d).energy (V.term x) (m x))
    (mass : ∀ i, (∑ x, if i∈ball (center x) (r x+d) then
      Real.exp (θ*tag x)*(Real.exp (μ*(ball (center x) (r x+d)).card)*m x) else 0) ≤ a)
    (J Δ : ℝ) (ω : Disorder) (o : ℕ) (U : unitaryGroup (Config L) ℂ)
    (form : inEigenbasis U (boxHam J Δ ω o L)=(D.short d).total+V.total+E.total) :
    let q := 4*Real.exp 1*a/ℓ
    q<1 → ∃ (A : Interaction L ι) (S : unitaryGroup (Config L) ℂ)
      (R : Interaction L (χ ⊕ (Finset (Fin L) ⊕ Finset (Fin L)))) (key' : (χ ⊕ (Finset (Fin L) ⊕ Finset (Fin L))) → ℝ),
      S.val=exp A.total ∧ DegreeBudget A tag p s μ θ a ∧
      inEigenbasis (S*U) (boxHam J Δ ω o L)=(D.short d).total+R.total ∧ R.Intervals ∧
      DegreeBudget R key' (2*p) s μ θ' (e+(2*(b*q/(1-q))+2*(e*q/(1-q)))) ∧
      (∀ x, A.term x=swGenerator (D.short d).energy (V.term x)) ∧
      (∀ x, A.region x=ball (center x) (r x+d)) ∧
      R=E.append ((lieTail A V elimCoeff).append (lieTail A E transportCoeff)) := by
  intro q small
  obtain ⟨A,reg,sk,can,ab,canonical⟩ := ratio_graded_generator D V diag ints center r d core herm tag m vb cap test mass
  have ai := intervals_of_balls center (fun x => r x+d) reg
  have vi := intervals_of_balls center r core
  have ne (j) : (V.region j).Nonempty := ⟨center j,by simp [core,ball]⟩
  have rp : 0 ≤ 2*p := by positivity
  have room0 : 0+ℓ*s ≤ θ := by linarith only [room,ht]
  have θle : θ' ≤ θ := by linarith only [room,mul_nonneg hℓ.le hs.le]
  have lift {ξ : Type} [Fintype ξ] {P : Interaction L ξ} {f : ξ → ℝ} {k c : ℝ}
      (w : DegreeBudget P f k s μ θ c) (h : 0 ≤ k) : P.Bounded (μ+ℓ) c := by
    simpa using w.withdraw h (η:=0) le_rfl hℓ.le room0
  have price : 4*Real.exp 1*a/(μ+ℓ-μ)<1 := by simpa [q] using small
  have e0 : elimCoeff 0=0 := by norm_num [elimCoeff]
  have t0 : transportCoeff 0=0 := by simp [transportCoeff]
  have el := lieTail_cert A V elimCoeff e0 elimCoeff_bounds ne ai vi hm
    (show μ<μ+ℓ by linarith) ha hb (lift ab hp) (lift vb hp) price
  have tr := lieTail_cert A E transportCoeff t0 transportCoeff_bounds ene ai ei hm
    (show μ<μ+ℓ by linarith) ha he (lift ab hp) (lift eb rp) price
  have outV := ab.lieTail vb hp hp hs hm ht hℓ ha hb room 1 elimCoeff elimCoeff_bounds ne small
  have outE := ab.lieTail eb hp rp hs hm ht hℓ ha he room 1 transportCoeff transportCoeff_bounds ene small
  simp only [cutoff_one e0,Nat.cast_one,one_mul,pow_one,← two_mul] at outV
  simp only [cutoff_one t0,Nat.cast_one,one_mul,pow_one] at outE
  have remain := (eb.relax rp le_rfl θle).append
    (outV.append (outE.relax (by positivity) (by linarith only [hp]) le_rfl))
  let S : unitaryGroup (Config L) ℂ := ⟨exp A.total,by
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

end BoundedMBL.Interaction
