import imbrie.ext.bounded_mbl.JointPrefixWindow
import imbrie.ext.bounded_mbl.LieFieldResponse
import imbrie.ext.bounded_mbl.PhysicalRatioLookahead
import imbrie.ext.bounded_mbl.ScheduledInduction
import Mathlib.Combinatorics.Pigeonhole

/-! # Joint gap control from supportwise field response

A piece on S can change at most |S| disjoint transitions. The exponential
support weight pays for that count, independently of the number of gaps.
Independent pivot resamplings then give an inverse Lipschitz bound on
every family admitting clear coordinate-by-coordinate interpolation. -/

open MBL Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.SupportRankResponse
open Multiscale Interaction
variable {L n : ℕ} {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

/-- The physical difference may be grouped by support even if the original
supports and indices differ between the two samples. -/
theorem gap_response {μ : ℝ} (hp : 0<μ) (A : Interaction L ι) (B : Interaction L κ)
    (s t : τ → Config L) (sep : ∀ i a b, s a i ≠ t a i → s b i ≠ t b i → a=b) :
    (∑ a, |(A.energy (s a)-A.energy (t a))-(B.energy (s a)-B.energy (t a))|) ≤
      (2/μ)*responseMass μ A B := by
  let T := difference A.bySupport B.bySupport rfl
  have et (u : Config L) : T.energy u=A.energy u-B.energy u := by
    have val {α : Type} [Fintype α] (V : Interaction L α) : V.energy u=(V.total u u).re := by
      simp [energy,total,Matrix.sum_apply,Complex.re_sum]
    have eq : T.total=A.total-B.total := by
      rw [← A.bySupport_total,← B.bySupport_total]
      simp [T,total,difference,Finset.sum_sub_distrib]
    simp only [val,eq,Matrix.sub_apply,Complex.sub_re]
  have each (S : Region L) : (S.card:ℝ) ≤ (1/μ)*Real.exp (μ*S.card) := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hp]
    linarith only [Real.add_one_le_exp (μ*S.card)]
  have rhs : 2*(∑ S, (S.card:ℝ)*‖A.piece S-B.piece S‖) ≤ (2/μ)*responseMass μ A B := by
    unfold responseMass
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S _
    have z := mul_le_mul_of_nonneg_right (each S) (norm_nonneg (A.piece S-B.piece S))
    exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  apply le_trans _ rhs
  convert disjoint_gap_variation T s t sep using 1
  · apply Finset.sum_congr rfl
    intro a _
    rw [et,et,sub_sub_sub_comm]
  · rfl

/-- ℓ¹ column cost of an actual one-field update. -/
theorem column {μ q : ℝ} (hp : 0<μ) {H : Disorder → Hulls L} {R : Disorder → Interaction L ι}
    (control : RemainderResponse H R μ q) (s t : τ → Config L)
    (sep : ∀ i a b, s a i ≠ t a i → s b i ≠ t b i → a=b)
    (i : Fin L) (ω : Disorder) (x y : ℝ) :
    let u := fun z => Function.update ω i.val z
    (∀ I ∈ H (u x), ¬NearHull i I) → (∀ I ∈ H (u y), ¬NearHull i I) →
    (∑ a, |((R (u x)).energy (s a)-(R (u x)).energy (t a))-
      ((R (u y)).energy (s a)-(R (u y)).energy (t a))|) ≤ (q/μ)*|x-y| := by
  intro u hx hy
  exact (gap_response hp _ _ s t sep).trans ((mul_le_mul_of_nonneg_left
    (control.secant i ω x y hx hy) (by positivity)).trans_eq (by ring))

/-- Vary the pivot vector while freezing all other physical fields. -/
def fiber (p : Fin n → Fin L) (base : Disorder) (v : Fin n → ℝ) : Disorder := fun i =>
  if h : ∃ j, (p j).val=i then v h.choose else base i

/-- The first k pivots use y, and the rest use x. -/
def hybrid (p : Fin n → Fin L) (base : Disorder) (x y : Fin n → ℝ) (k : ℕ) :=
  fiber p base (fun j => if j.val<k then y j else x j)

def HybridClear (H : Disorder → Hulls L) (p : Fin n → Fin L) (base : Disorder)
    (x y : Fin n → ℝ) : Prop := ∀ j : Fin n,
    (∀ I ∈ H (hybrid p base x y j.val), ¬NearHull (p j) I) ∧
    (∀ I ∈ H (hybrid p base x y (j.val+1)), ¬NearHull (p j) I)

private theorem fiber_site (p : Fin n → Fin L) (inj : Function.Injective p) (base v) (j : Fin n) :
    fiber p base v (p j).val=v j := by
  have h : ∃ u, (p u).val=(p j).val := ⟨j,rfl⟩
  simp [fiber,h,inj (Fin.ext h.choose_spec)]

private theorem hybrid_change (p : Fin n → Fin L) (inj : Function.Injective p) (base : Disorder)
    (x y : Fin n → ℝ) (j : Fin n) :
    let old := hybrid p base x y j.val
    Function.update old (p j).val (x j)=old ∧
    Function.update old (p j).val (y j)=hybrid p base x y (j.val+1) := by
  intro old
  have atj : old (p j).val=x j := by simp [old,hybrid,fiber_site p inj]
  refine ⟨atj ▸ Function.update_eq_self _ _,?_⟩
  funext i
  by_cases eq : i=(p j).val
  · subst i; simp [hybrid,fiber_site p inj]
  · rw [Function.update_of_ne eq]
    dsimp only [old,hybrid,fiber]
    split
    · rename_i h
      have ne : h.choose ≠ j := fun z => eq (z ▸ h.choose_spec.symm)
      have nval : h.choose.val ≠ j.val := fun z => ne (Fin.ext z)
      by_cases hlt : h.choose.val<j.val <;> simp [hlt,show (h.choose.val<j.val+1) ↔ h.choose.val<j.val by omega]
    · rfl

private theorem telescope (f : ℕ → ℝ) :
    (∑ j : Fin n, (f (j.val+1)-f j.val))=f n-f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f (k+1)-f k),Finset.sum_range_sub]

private theorem hybrid_zero (p : Fin n → Fin L) (base x y) : hybrid p base x y 0=fiber p base x := by
  simp [hybrid]

private theorem hybrid_all (p : Fin n → Fin L) (base x y) : hybrid p base x y n=fiber p base y := by
  simp [hybrid]

/-- Across a vector resampling, the column estimates add, with no factor
depending on the number of disjoint tested gaps. -/
theorem correction_lipschitz {μ q : ℝ} (hp : 0<μ) {H : Disorder → Hulls L}
    {R : Disorder → Interaction L ι} (control : RemainderResponse H R μ q)
    (s t : τ → Config L) (sep : ∀ i a b, s a i≠t a i → s b i≠t b i → a=b)
    (p : Fin n → Fin L) (inj : Function.Injective p) (base : Disorder) (x y : Fin n → ℝ)
    (clear : HybridClear H p base x y) :
    let r := fun v a => (R (fiber p base v)).energy (s a)-(R (fiber p base v)).energy (t a)
    (∑ a, |r y a-r x a|) ≤ (q/μ)*∑ j, |y j-x j| := by
  intro r
  let g := fun k a => (R (hybrid p base x y k)).energy (s a)-(R (hybrid p base x y k)).energy (t a)
  have tel (a) : (∑ j : Fin n, (g (j.val+1) a-g j.val a))=r y a-r x a := by
    simpa only [g,r,hybrid_all,hybrid_zero] using telescope (n:=n) (fun k => g k a)
  have step (j : Fin n) : (∑ a, |g (j.val+1) a-g j.val a|) ≤ (q/μ)*|y j-x j| := by
    obtain ⟨old,next⟩ := hybrid_change p inj base x y j
    have z := column hp control s t sep (p j) (hybrid p base x y j.val) (y j) (x j)
    dsimp only at z
    rw [next,old] at z
    exact z (clear j).2 (clear j).1
  simp_rw [← tel]
  refine (Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs (fun j : Fin n => g (j.val+1) a-g j.val a) _)).trans ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => step j


/-- The independent bare gaps on a fiber form a diagonal map on the
chosen coordinates, including arbitrary Ising couplings and spectators. -/
theorem bare_displacement (Δ : ℝ) (s t : Fin n → Config L)
    (sep : ∀ i a b, s a i≠t a i → s b i≠t b i → a=b)
    (p : Fin n → Fin L) (inj : Function.Injective p) (flip : ∀ a, s a (p a)≠t a (p a))
    (base : Disorder) (x y : Fin n → ℝ) (a : Fin n) :
    let g := fun v => bareEnergy Δ (fiber p base v) 0 L (s a)-bareEnergy Δ (fiber p base v) 0 L (t a)
    |g y-g x|=2*|y a-x a| := by
  intro g
  let f := fun k => bareEnergy Δ (hybrid p base x y k) 0 L (s a)-bareEnergy Δ (hybrid p base x y k) 0 L (t a)
  let sign := (Anderson.zsign (s a (p a))).re-(Anderson.zsign (t a (p a))).re
  have step (j : Fin n) : f (j.val+1)-f j.val = if j=a then (y a-x a)*sign else 0 := by
    obtain ⟨old,next⟩ := hybrid_change p inj base x y j
    have change (u : Config L) := bareEnergy_field_secant Δ 0 (p j) u (hybrid p base x y j.val) (y j) (x j)
    simp only [zero_add,next,old] at change
    dsimp only [f]
    rw [sub_sub_sub_comm,change,change,← mul_sub]
    by_cases eq : j=a
    · simp [eq,sign]
    · have atj : s a (p j)=t a (p j) := by by_contra h; exact eq (sep _ _ _ (flip j) h)
      simp [eq,atj]
  have tel := telescope (n:=n) f
  simp only [step,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at tel
  have fsign := flip a
  have mag : |sign|=2 := by
    dsimp only [sign]
    generalize s a (p a)=u at fsign ⊢
    generalize t a (p a)=v at fsign ⊢
    fin_cases u <;> fin_cases v <;> norm_num [Anderson.zsign] at *
  have eq : (y a-x a)*sign=g y-g x := by simpa only [f,g,hybrid_all,hybrid_zero] using tel
  rw [← eq,abs_mul,mag,mul_comm]

/-- Resampling margin for an energy map already installed on physical labels. -/
def gapDistance (E : Disorder → Config L → ℝ) (s t : τ → Config L)
    (p : Fin n → Fin L) (base : Disorder) (x y : Fin n → ℝ) : ℝ :=
  let g := fun v a => E (fiber p base v) (s a)-E (fiber p base v) (t a)
  ∑ a, |g y a-g x a|

/-- An installation costs q/μ in the previous lower margin. This applies
to an already dressed diagonal and to arbitrary resampling paths on which
the previous estimate is available. -/
theorem install_after {μ q γ : ℝ} (hp : 0<μ) {H : Disorder → Hulls L}
    {R : Disorder → Interaction L ι} (control : RemainderResponse H R μ q)
    (E : Disorder → Config L → ℝ) (s t : τ → Config L)
    (sep : ∀ i a b, s a i≠t a i → s b i≠t b i → a=b)
    (p : Fin n → Fin L) (inj : Function.Injective p) (base : Disorder) (x y : Fin n → ℝ)
    (clear : HybridClear H p base x y)
    (old : γ*(∑ a, |y a-x a|) ≤ gapDistance E s t p base x y) :
    (γ-q/μ)*(∑ a, |y a-x a|) ≤
      gapDistance (fun ω u => E ω u+(R ω).energy u) s t p base x y := by
  let G := fun v a => E (fiber p base v) (s a)-E (fiber p base v) (t a)
  let C := fun v a => (R (fiber p base v)).energy (s a)-(R (fiber p base v)).energy (t a)
  let N := fun v a => (E (fiber p base v) (s a)+(R (fiber p base v)).energy (s a))-
    (E (fiber p base v) (t a)+(R (fiber p base v)).energy (t a))
  have row (a : τ) : |G y a-G x a| ≤ |N y a-N x a|+|C y a-C x a| := by
    apply le_trans _ (abs_sub (N y a-N x a) (C y a-C x a))
    apply le_of_eq
    congr 1; dsimp only [G,C,N]; abel
  have z := Finset.sum_le_sum fun a (_ : a∈(Finset.univ : Finset τ)) => row a
  rw [Finset.sum_add_distrib] at z
  have err := correction_lipschitz hp control s t sep p inj base x y clear
  change (∑ a, |C y a-C x a|) ≤ _ at err
  change _ ≤ ∑ a, |G y a-G x a| at old
  change _ ≤ ∑ a, |N y a-N x a|
  linarith only [old,z,err]

/-- For the exact installation of a remainder diagonal, the gap map has
a uniform inverse Lipschitz bound on clear interpolations whenever q/μ<2.
In particular equal dressed gaps force equal pivot fields there. -/
theorem installed_inverse {μ q : ℝ} (hp : 0<μ) {H : Disorder → Hulls L}
    {R : Disorder → Interaction L ι} (control : RemainderResponse H R μ q)
    (Δ : ℝ) (s t : Fin n → Config L) (sep : ∀ i a b, s a i≠t a i → s b i≠t b i → a=b)
    (p : Fin n → Fin L) (inj : Function.Injective p) (flip : ∀ a, s a (p a)≠t a (p a))
    (base : Disorder) (x y : Fin n → ℝ) (clear : HybridClear H p base x y) :
    let E := fun v u => bareEnergy Δ (fiber p base v) 0 L u+(R (fiber p base v)).energy u
    let g := fun v a => E v (s a)-E v (t a)
    (2-q/μ)*(∑ a, |y a-x a|) ≤ ∑ a, |g y a-g x a| := by
  change _ ≤ gapDistance (fun ω u => bareEnergy Δ ω 0 L u+(R ω).energy u) s t p base x y
  apply install_after hp control (fun ω u => bareEnergy Δ ω 0 L u) s t sep p inj base x y clear
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => (bare_displacement Δ s t sep p inj flip base x y a).symm.le

/-- A complete finite history of direct diagonal installations spends the
sum of its support-response costs. Each step may have different support
labels, hulls and spatial weights. -/
theorem history_inverse {idx : ℕ → Type} [∀ k, Fintype (idx k)]
    (Δ : ℝ) (m : ℕ) (μ q : ℕ → ℝ) (H : ℕ → Disorder → Hulls L)
    (R : (k : ℕ) → Disorder → Interaction L (idx k)) (E : ℕ → Disorder → Config L → ℝ)
    (start : ∀ ω u, E 0 ω u=bareEnergy Δ ω 0 L u)
    (step : ∀ k < m, ∀ ω u, E (k+1) ω u=E k ω u+(R k ω).energy u)
    (hp : ∀ k < m, 0<μ k) (control : ∀ k < m, RemainderResponse (H k) (R k) (μ k) (q k))
    (s t : Fin n → Config L) (sep : ∀ i a b, s a i≠t a i → s b i≠t b i → a=b)
    (p : Fin n → Fin L) (inj : Function.Injective p) (flip : ∀ a, s a (p a)≠t a (p a))
    (base : Disorder) (x y : Fin n → ℝ) (clear : ∀ k < m, HybridClear (H k) p base x y) :
    (2-∑ k∈Finset.range m, q k/μ k)*(∑ a, |y a-x a|) ≤ gapDistance (E m) s t p base x y := by
  induction m with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,sub_zero,gapDistance,start,Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => (bare_displacement Δ s t sep p inj flip base x y a).symm.le
  | succ m ih =>
    have old := ih (fun k hk => step k (by omega)) (fun k hk => hp k (by omega))
      (fun k hk => control k (by omega)) (fun k hk => clear k (by omega))
    have upd := install_after (hp m (by omega)) (control m (by omega)) (E m) s t sep p inj
      base x y (clear m (by omega)) old
    have eq : E (m+1)=fun ω u => E m ω u+(R m ω).energy u := funext fun ω => funext (step m (by omega) ω)
    rwa [eq,Finset.sum_range_succ,← sub_sub]


/-- The remainder field of the actual scheduled class pays this increment,
independently of the number of disjoint transitions. An old lower margin
is needed for D when earlier installations have not been recorded. -/
theorem scheduled_install {J Δ : ℝ} {sched : Schedule} {k : ℕ} {x : ScaleClass J Δ sched L k}
    {q c γ : ℝ} (reg : x.SplitRegular q c) (s t : τ → Config L)
    (sep : ∀ i a b, s a i≠t a i → s b i≠t b i → a=b)
    (p : Fin n → Fin L) (inj : Function.Injective p) (base : Disorder) (v w : Fin n → ℝ)
    (clear : HybridClear (fun ω => paidHulls (x.layers ω)) p base v w)
    (old : γ*(∑ a, |w a-v a|) ≤ gapDistance (fun ω => (x.D ω).energy) s t p base v w) :
    (γ-q/sched.μ k)*(∑ a, |w a-v a|) ≤
      gapDistance (fun ω u => (x.D ω).energy u+(x.R ω).energy u) s t p base v w :=
  install_after (sched.floor_pos.trans_le (sched.floor_le k)) reg.remainder
    (fun ω => (x.D ω).energy) s t sep p inj base v w clear old

/-- In the global physical sweep screened at x = √|J|, every clear hybrid
fiber retains an inverse margin 2−K|J| for arbitrary disjoint transitions.
The resulting energies are the actual diagonal of the fully rotated XXZ
Hamiltonian. The constant and hopping threshold are volume independent. -/
theorem physical_sweep_inverse :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ {J x : ℝ}, 0 < x → x ≤ δ → |J|=x^2 → ∀ (Δ : ℝ)
      (L n : ℕ) (s t : Fin n → Config L),
      (∀ i a b, s a i≠t a i → s b i≠t b i → a=b) →
      ∀ (p : Fin n → Fin L), Function.Injective p → (∀ a, s a (p a)≠t a (p a)) →
      ∀ (base : Disorder) (v w : Fin n → ℝ),
      HybridClear (PhysicalRatioLookahead.hulls J Δ x) p base v w →
        1 ≤ 2-K*|J| ∧
        (2-K*|J|)*(∑ a, |w a-v a|) ≤
          gapDistance (fun ω z => ((PhysicalRatioLookahead.rotated J Δ x ω) z z).re) s t p base v w := by
  obtain ⟨δ,K,dp,kp,run⟩ := PhysicalRatioLookahead.scaled_diagonal_response
  refine ⟨δ,K,dp,kp,?_⟩
  intro J x hx sm hop Δ L n s t sep p inj flip base v w clear
  obtain ⟨cap,response,diag⟩ := run hx sm hop Δ L
  refine ⟨by rw [hop]; linarith,?_⟩
  have z := installed_inverse (by norm_num : (0:ℝ)<1) response Δ s t sep p inj flip base v w clear
  simpa only [gapDistance,diag,hop,div_one] using z


/-- All disorder read by one physical failed-bond decision is contained
in its paid radius-six window, including the truncated end windows. -/
private theorem first_window_congr (J Δ g : ℝ) (j : Fin L) (ω ν : Disorder)
    (eq : ∀ i ∈ ball j 6, ω i.val=ν i.val) :
    j∈failedMask J Δ g L ω ↔ j∈failedMask J Δ g L ν := by
  classical
  let o := residualStart j 5
  let m := residualLength j 5
  have read (t : Fin m) : ω (o+t.val)=ν (o+t.val) := by
    have ht := t.isLt
    dsimp [m,residualLength,residualStart] at ht
    have valid : o+t.val<L := by dsimp [o,residualStart]; omega
    apply eq (⟨o+t.val,valid⟩ : Fin L)
    simp [ball,o,residualStart]
    omega
  have he : boxHam J Δ ω o m=boxHam J Δ ν o m := by
    unfold boxHam chainHam
    apply Finset.sum_congr rfl
    intro t _
    simp [read t]
  have same : BoxSep J Δ ω o m g ↔ BoxSep J Δ ν o m g := by
    unfold BoxSep boxEig; simp_rw [he]
  simpa only [failedMask,Finset.mem_filter,Finset.mem_univ,true_and,passingCore,id_eq,zero_add]
    using and_congr_right (a:=j.val+1<L) (fun _ => not_congr same)

private theorem fail_free (J Δ g : ℝ) (j i : Fin L) (ω : Disorder) (hi : i∈ball j 6)
    (clear : ∀ I∈PhysicalRatioLookahead.hulls J Δ g ω, ¬NearHull i I) :
    j∉failedMask J Δ g L ω := by
  intro fj
  exact clear _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,fj,rfl⟩))
    ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_add_right ..,Nat.le_add_right ..⟩⟩

/-- For separated pivots, every local testing window reads at most one
of the chosen fields. All mixed samples therefore retain exactly the same
first failed mask as the common clear endpoints, including its run hulls. -/
theorem physical_hybrid_mask (J Δ g : ℝ) (p : Fin n → Fin L)
    (spaced : ∀ a b, a≠b → (p a).val+12 < (p b).val ∨ (p b).val+12 < (p a).val)
    (base : Disorder) (x y : Fin n → ℝ)
    (hx : ∀ a, ∀ I∈PhysicalRatioLookahead.hulls J Δ g (fiber p base x), ¬NearHull (p a) I)
    (hy : ∀ a, ∀ I∈PhysicalRatioLookahead.hulls J Δ g (fiber p base y), ¬NearHull (p a) I)
    (k : ℕ) : failedMask J Δ g L (hybrid p base x y k)=failedMask J Δ g L (fiber p base x) := by
  classical
  ext j
  have agree (v w : Fin n → ℝ) (same : ∀ a, p a∈ball j 6 → v a=w a) :
      j∈failedMask J Δ g L (fiber p base v) ↔ j∈failedMask J Δ g L (fiber p base w) := by
    apply first_window_congr
    intro i hi
    unfold fiber
    split
    · rename_i h
      exact same _ ((Fin.ext h.choose_spec).symm ▸ hi)
    · rfl
  let mix := fun a : Fin n => if a.val<k then y a else x a
  change (j∈failedMask J Δ g L (fiber p base mix)) ↔ _
  by_cases hit : ∃ a, p a∈ball j 6
  · obtain ⟨a,ha⟩ := hit
    have unique (b : Fin n) (hb : p b∈ball j 6) : b=a := by
      by_contra ne
      have far := spaced b a ne
      simp [ball] at ha hb; omega
    by_cases moved : a.val<k
    · have same := agree mix y (fun b hb => by simp [mix,unique b hb,moved])
      rw [same]
      exact iff_of_false (fail_free J Δ g j _ _ ha (hy a)) (fail_free J Δ g j _ _ ha (hx a))
    · exact agree mix x (fun b hb => by simp [mix,unique b hb,moved])
  · exact agree mix x (fun a ha => False.elim (hit ⟨a,ha⟩))

/-- Clearance at the two actual samples implies every required hybrid
clearance for the physical first sweep with pivots more than 12 sites
apart. The condition involves only physical endpoint events. -/
theorem physical_hybrid_clear (J Δ g : ℝ) (p : Fin n → Fin L)
    (spaced : ∀ a b, a≠b → (p a).val+12 < (p b).val ∨ (p b).val+12 < (p a).val)
    (base : Disorder) (x y : Fin n → ℝ)
    (hx : ∀ a, ∀ I∈PhysicalRatioLookahead.hulls J Δ g (fiber p base x), ¬NearHull (p a) I)
    (hy : ∀ a, ∀ I∈PhysicalRatioLookahead.hulls J Δ g (fiber p base y), ¬NearHull (p a) I) :
    HybridClear (PhysicalRatioLookahead.hulls J Δ g) p base x y := by
  have clr (k : ℕ) (a : Fin n) :
      ∀ I∈PhysicalRatioLookahead.hulls J Δ g (hybrid p base x y k), ¬NearHull (p a) I := by
    unfold PhysicalRatioLookahead.hulls
    rw [physical_hybrid_mask J Δ g p spaced base x y hx hy k]
    exact hx a
  exact fun j => ⟨clr j.val j,clr (j.val+1) j⟩


/-- A deterministic residue class preserves at least one thirteenth of
any injective family of candidate pivots, with disjoint testing windows.
This remains valid for arbitrarily dense initial exchange families. -/
theorem exists_spaced_subfamily (p : Fin n → Fin L) (inj : Function.Injective p) :
    ∃ d : ℕ, n ≤ 13*d ∧ ∃ f : Fin d ↪ Fin n, ∀ a b, a≠b →
      (p (f a)).val+12 < (p (f b)).val ∨ (p (f b)).val+12 < (p (f a)).val := by
  classical
  by_cases zero : n=0
  · subst n
    exact ⟨0,by decide,Function.Embedding.refl _,fun a => Fin.elim0 a⟩
  let color := fun a : Fin n => (⟨(p a).val%13,Nat.mod_lt _ (by decide)⟩ : Fin 13)
  have count : Fintype.card (Fin 13)*((n-1)/13)<Fintype.card (Fin n) := by simp; omega
  obtain ⟨j,more⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card color count
  let S := Finset.univ.filter (fun a => color a=j)
  let d := S.card
  let e : Fin d ≃ S := (Fintype.equivFinOfCardEq (by simp [d])).symm
  let f : Fin d ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  have cls (a : Fin d) : (p (f a)).val%13=j.val :=
    congrArg Fin.val (Finset.mem_filter.mp (e a).property).2
  change (n-1)/13 < d at more
  refine ⟨d,by omega,f,?_⟩
  intro a b ne
  have distinct : (p (f a)).val≠(p (f b)).val := fun z => ne (f.injective (inj (Fin.ext z)))
  have ca := cls a
  have cb := cls b
  omega

end BoundedMBL.SupportRankResponse
