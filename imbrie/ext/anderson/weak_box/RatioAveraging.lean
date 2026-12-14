import Mathlib

/-! Conditional spectral averaging for the open one-dimensional chain.
The index of a site in the Dirichlet recurrence counts from the right.
Index zero is the exterior Dirichlet site and index one is the last physical site. -/

namespace AndersonTransfer

open MeasureTheory
open scoped ENNReal
noncomputable section

/-- Dirichlet solution for one fixed exterior potential. The value at the last site is one. -/
def dirichletValue (p : ℕ → ℝ) (E : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => (E - p n) * dirichletValue p E (n+1) - dirichletValue p E n

theorem measurable_dirichletValue (p : ℕ → ℝ) (n : ℕ) :
    Measurable (fun E => dirichletValue p E n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact measurable_const
  | one => exact measurable_const
  | more n ih ih' =>
    exact ((measurable_id.sub measurable_const).mul ih').sub ih

/-- Energy derivative of the Dirichlet solution, obtained from its recurrence. -/
def dirichletSlope (p : ℕ → ℝ) (E : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n + 2 => dirichletValue p E (n+1) +
      (E - p n) * dirichletSlope p E (n+1) - dirichletSlope p E n

theorem hasDerivAt_dirichletValue (p : ℕ → ℝ) (n : ℕ) (E : ℝ) :
    HasDerivAt (fun t => dirichletValue p t n) (dirichletSlope p E n) E := by
  induction n using Nat.twoStepInduction with
  | zero => exact hasDerivAt_const _ _
  | one => exact hasDerivAt_const _ _
  | more n ih ih' =>
    have h := (((hasDerivAt_id' E).sub_const (p n)).mul ih').sub ih
    convert h using 1
    · funext t
      simp [dirichletValue]
    · simp [dirichletSlope]

/-- The discrete Wronskian equals the sum of squared amplitudes from the exterior end. -/
theorem dirichlet_wronskian (p : ℕ → ℝ) (E : ℝ) (n : ℕ) :
    dirichletSlope p E (n+1) * dirichletValue p E n -
      dirichletValue p E (n+1) * dirichletSlope p E n =
        ∑ i ∈ Finset.range (n+1), (dirichletValue p E i)^2 := by
  induction n with
  | zero => simp [dirichletValue, dirichletSlope]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    change (dirichletValue p E (n+1) + (E-p n) * dirichletSlope p E (n+1) -
      dirichletSlope p E n) * dirichletValue p E (n+1) -
      ((E-p n) * dirichletValue p E (n+1) - dirichletValue p E n) *
        dirichletSlope p E (n+1) = _
    ring

/-- Derivative of the negative adjacent ratio at the anchor, including the empty end. -/
theorem hasDerivAt_neg_dirichletRatio (p : ℕ → ℝ) (E : ℝ) (n : ℕ)
    (hne : dirichletValue p E (n+1) ≠ 0) :
    HasDerivAt (fun t => -(dirichletValue p t n / dirichletValue p t (n+1)))
      ((∑ i ∈ Finset.range (n+1), (dirichletValue p E i)^2) /
        (dirichletValue p E (n+1))^2) E := by
  convert (((hasDerivAt_dirichletValue p n E).div
    (hasDerivAt_dirichletValue p (n+1) E) hne).neg) using 1
  rw [← dirichlet_wronskian p E n]
  ring

/-- For two Dirichlet ends, the derivative of the anchor potential equals one
plus both exterior squared norms after normalization of the anchor amplitude to one. -/
theorem hasDerivAt_anchorPotential (left right : ℕ → ℝ) (m n : ℕ) (E : ℝ)
    (hl : dirichletValue left E (m+1) ≠ 0) (hr : dirichletValue right E (n+1) ≠ 0) :
    HasDerivAt (fun t => t - dirichletValue left t m / dirichletValue left t (m+1)
        - dirichletValue right t n / dirichletValue right t (n+1))
      (1 + (∑ i ∈ Finset.range (m+1), (dirichletValue left E i)^2) /
          (dirichletValue left E (m+1))^2
         + (∑ i ∈ Finset.range (n+1), (dirichletValue right E i)^2) /
          (dirichletValue right E (n+1))^2) E := by
  have h := ((hasDerivAt_id' E).add (hasDerivAt_neg_dirichletRatio left E m hl)).add
    (hasDerivAt_neg_dirichletRatio right E n hr)
  convert h using 1

/-- Any solution on a finite exterior segment is a multiple of its Dirichlet solution. -/
theorem eq_mul_dirichletValue (p : ℕ → ℝ) (E : ℝ) (f : ℕ → ℝ) (x : ℕ)
    (hzero : f 0 = 0)
    (hrec : ∀ n, n + 2 ≤ x → f (n+2) = (E - p n) * f (n+1) - f n)
    {j : ℕ} (hj : j ≤ x) : f j = f 1 * dirichletValue p E j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [dirichletValue, hzero]
  | one => simp [dirichletValue]
  | more n ih ih' =>
    rw [hrec n hj, ih (by omega), ih' (by omega)]
    simp only [dirichletValue]
    ring

/-- The mass strictly outside the anchor, expressed using its amplitude and
the fixed-potential Dirichlet solution. -/
theorem exterior_mass (p : ℕ → ℝ) (E : ℝ) (f : ℕ → ℝ) (x : ℕ)
    (hzero : f 0 = 0) (hrec : ∀ n, n+2 ≤ x → f (n+2) = (E-p n)*f (n+1)-f n)
    (hx : dirichletValue p E x ≠ 0) :
    (∑ i ∈ Finset.range x, (f i)^2) =
      (f x)^2 * ((∑ i ∈ Finset.range x, (dirichletValue p E i)^2) /
        (dirichletValue p E x)^2) := by
  have atAnchor := eq_mul_dirichletValue p E f x hzero hrec (le_refl x)
  calc
    _ = ((f x)^2 / (dirichletValue p E x)^2) *
          ∑ i ∈ Finset.range x, (dirichletValue p E i)^2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [eq_mul_dirichletValue p E f x hzero hrec (Finset.mem_range.mp hi).le, atAnchor]
      field_simp
    _ = _ := by ring

/-- A normalized eigenvector gives the exact reciprocal Jacobian at any regular energy.
The two sequences start at opposite Dirichlet ends and share the anchor amplitude. -/
theorem anchor_weight_mul_jacobian (left right f h : ℕ → ℝ) (m n : ℕ) (E : ℝ)
    (hl : dirichletValue left E (m+1) ≠ 0) (hr : dirichletValue right E (n+1) ≠ 0)
    (hf0 : f 0 = 0) (hh0 : h 0 = 0)
    (hf : ∀ i, i+2 ≤ m+1 → f (i+2) = (E-left i)*f (i+1)-f i)
    (hh : ∀ i, i+2 ≤ n+1 → h (i+2) = (E-right i)*h (i+1)-h i)
    (hsame : h (n+1) = f (m+1))
    (hnorm : (∑ i ∈ Finset.range (m+1), (f i)^2) + (f (m+1))^2 +
             (∑ i ∈ Finset.range (n+1), (h i)^2) = 1) :
    |1 + (∑ i ∈ Finset.range (m+1), (dirichletValue left E i)^2) /
            (dirichletValue left E (m+1))^2 +
         (∑ i ∈ Finset.range (n+1), (dirichletValue right E i)^2) /
            (dirichletValue right E (n+1))^2| * (f (m+1))^2 = 1 := by
  rw [abs_of_nonneg (by positivity)]
  rw [exterior_mass left E f (m+1) hf0 hf hl,
      exterior_mass right E h (n+1) hh0 hh hr, hsame] at hnorm
  linear_combination hnorm

/-- The eigenvector product equals its spectral weight times an energy-dependent ratio.
If the amplitude at the anchor vanishes, both sides vanish even at a pole. -/
theorem abs_product_eq_weight_ratio (p : ℕ → ℝ) (E : ℝ) (f : ℕ → ℝ) {x y : ℕ}
    (hy : y ≤ x) (hzero : f 0 = 0)
    (hrec : ∀ n, n + 2 ≤ x → f (n+2) = (E - p n) * f (n+1) - f n) :
    |f x * f y| = (f x)^2 * |dirichletValue p E y / dirichletValue p E x| := by
  by_cases hx : f x = 0
  · simp [hx]
  have eqAt := eq_mul_dirichletValue p E f x hzero hrec (le_refl x)
  have hxU : dirichletValue p E x ≠ 0 := by
    intro h
    exact hx (by simpa [h] using eqAt)
  have eqY := eq_mul_dirichletValue p E f x hzero hrec hy
  have hcross : f y = f x * (dirichletValue p E y / dirichletValue p E x) := by
    rw [eqAt, eqY]
    field_simp
  rw [hcross, ← mul_assoc, ← sq, abs_mul, abs_of_nonneg (sq_nonneg _)]

/-- Change variables on one spectral branch and cancel the anchor weight against the
Jacobian. The exceptional null set may contain the unperturbed value of the potential. -/
theorem spectral_branch_integral (S : Set ℝ) (F J eigenvalue weight : ℝ → ℝ)
    (g test : ℝ → ℝ≥0∞) (hS : MeasurableSet S)
    (hderiv : ∀ E ∈ S, HasDerivWithinAt F (J E) S E) (hinj : Set.InjOn F S)
    (hlevel : ∀ E ∈ S, eigenvalue (F E) = E)
    (hcancel : ∀ E ∈ S, |J E| * weight (F E) = 1)
    (hvanish : ∀ᵐ v : ℝ, v ∉ F '' S → weight v = 0) :
    (∫⁻ v, g v * (ENNReal.ofReal (weight v) * test (eigenvalue v))) =
      ∫⁻ E in S, g (F E) * test E := by
  let a := fun v => g v * (ENNReal.ofReal (weight v) * test (eigenvalue v))
  have himg : MeasurableSet (F '' S) :=
    hS.image_of_continuousOn_injOn (fun E hE => (hderiv E hE).continuousWithinAt) hinj
  calc
    _ = ∫⁻ v, (F '' S).indicator a v := by
      apply lintegral_congr_ae
      filter_upwards [hvanish] with v hv
      by_cases h : v ∈ F '' S
      · simp [a,h]
      · simp [a,h,hv h]
    _ = ∫⁻ v in F '' S, a v := lintegral_indicator himg _
    _ = ∫⁻ E in S, ENNReal.ofReal |J E| * a (F E) := by
      simpa only [ContinuousLinearMap.det_toSpanSingleton] using
        lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
          (fun E hE => (hderiv E hE).hasFDerivWithinAt) hinj a
    _ = _ := by
      apply setLIntegral_congr_fun hS
      intro E hE
      have hw : ENNReal.ofReal |J E| * ENNReal.ofReal (weight (F E)) = 1 := by
        rw [← ENNReal.ofReal_mul (abs_nonneg _), hcancel E hE, ENNReal.ofReal_one]
      dsimp [a]
      rw [hlevel E hE]
      calc
        _ = (ENNReal.ofReal |J E| * ENNReal.ofReal (weight (F E))) *
            (g (F E) * test E) := by ac_rfl
        _ = _ := by rw [hw,one_mul]

/-- Exact one-site average of the absolute eigenvector correlator on a finite interval.
The disjoint sets are the energy branches for a site potential v = F(E). The right
side retains the density at F(E). No uniform upper bound on the density is used. -/
theorem conditional_correlator_integral {ι : Type*} [Fintype ι]
    (p : ℕ → ℝ) {x y : ℕ} (hy : y ≤ x)
    (val : ℝ → ι → ℝ) (amp : ℝ → ι → ℕ → ℝ) (F J : ℝ → ℝ) (S : ι → Set ℝ)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    (hval : ∀ k, Measurable fun v => val v k)
    (hweight : ∀ k, Measurable fun v => (amp v k x)^2)
    (hzero : ∀ v k, amp v k 0 = 0)
    (hrec : ∀ v k n, n+2 ≤ x →
      amp v k (n+2) = (val v k - p n) * amp v k (n+1) - amp v k n)
    (hS : ∀ k, MeasurableSet (S k))
    (hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) S)
    (hderiv : ∀ k E, E ∈ S k → HasDerivWithinAt F (J E) (S k) E)
    (hinj : ∀ k, Set.InjOn F (S k))
    (hlevel : ∀ k E, E ∈ S k → val (F E) k = E)
    (hcancel : ∀ k E, E ∈ S k → |J E| * (amp (F E) k x)^2 = 1)
    (hvanish : ∀ k, ∀ᵐ v : ℝ, v ∉ F '' S k → (amp v k x)^2 = 0) :
    (∫⁻ v, g v * ∑ k, ENNReal.ofReal |amp v k x * amp v k y|) =
      ∫⁻ E in ⋃ k, S k, g (F E) *
        ENNReal.ofReal |dirichletValue p E y / dirichletValue p E x| := by
  let test := fun E => ENNReal.ofReal |dirichletValue p E y / dirichletValue p E x|
  have htest : Measurable test :=
    ENNReal.measurable_ofReal.comp
      ((measurable_dirichletValue p y).div (measurable_dirichletValue p x)).abs
  let term := fun k v => g v * (ENNReal.ofReal ((amp v k x)^2) * test (val v k))
  have hm : ∀ k, Measurable (term k) := fun k =>
    hg.mul ((ENNReal.measurable_ofReal.comp (hweight k)).mul (htest.comp (hval k)))
  calc
    _ = ∫⁻ v, ∑ k, term k v := by
      apply lintegral_congr
      intro v
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [abs_product_eq_weight_ratio p (val v k) (amp v k) hy
        (hzero v k) (hrec v k), ENNReal.ofReal_mul (sq_nonneg _)]
    _ = ∑ k, ∫⁻ v, term k v := lintegral_finsetSum _ (fun k _ => hm k)
    _ = ∑ k, ∫⁻ E in S k, g (F E) * test E := by
      refine Finset.sum_congr rfl fun k _ => ?_
      exact spectral_branch_integral (S k) F J (fun v => val v k)
        (fun v => (amp v k x)^2) g test (hS k) (hderiv k) (hinj k) (hlevel k)
        (hcancel k) (hvanish k)
    _ = _ := by
      simpa only [Finset.mem_univ, Set.iUnion_true] using
        (lintegral_biUnion_finset hdisj (fun k _ => hS k)
          (fun E => g (F E) * test E)).symm

/-- With amplitudes indexed from each exterior end, these are the values of the anchor
potential that make an energy an eigenvalue whenever both anchor denominators are nonzero. -/
def anchorPotential (left right : ℕ → ℝ) (m n : ℕ) (E : ℝ) : ℝ :=
  E - dirichletValue left E m / dirichletValue left E (m+1)
    - dirichletValue right E n / dirichletValue right E (n+1)

/-- On every nonnodal eigenvector, the anchor equation identifies the actual potential.
The result also proves that neither of the two anchor denominators vanishes. -/
theorem potential_of_nonnodal_mode (left right f h : ℕ → ℝ) (m n : ℕ) (E v : ℝ)
    (hf0 : f 0 = 0) (hh0 : h 0 = 0)
    (hf : ∀ i, i+2 ≤ m+1 → f (i+2) = (E-left i)*f (i+1)-f i)
    (hh : ∀ i, i+2 ≤ n+1 → h (i+2) = (E-right i)*h (i+1)-h i)
    (hsame : h (n+1) = f (m+1)) (hne : f (m+1) ≠ 0)
    (hrow : f m + v * f (m+1) + h n = E * f (m+1)) :
    dirichletValue left E (m+1) ≠ 0 ∧ dirichletValue right E (n+1) ≠ 0 ∧
      anchorPotential left right m n E = v := by
  have fl := eq_mul_dirichletValue left E f (m+1) hf0 hf (le_refl _)
  have fr := eq_mul_dirichletValue right E h (n+1) hh0 hh (le_refl _)
  have hl : dirichletValue left E (m+1) ≠ 0 := by
    intro hz
    exact hne (by simpa [hz] using fl)
  have hr : dirichletValue right E (n+1) ≠ 0 := by
    intro hz
    exact hne (by simpa [hz,hsame] using fr)
  have lratio : f (m+1) * (dirichletValue left E m / dirichletValue left E (m+1)) = f m := by
    rw [fl, eq_mul_dirichletValue left E f (m+1) hf0 hf (Nat.le_succ m)]
    field_simp
  have rratio : f (m+1) * (dirichletValue right E n / dirichletValue right E (n+1)) = h n := by
    rw [← hsame, fr, eq_mul_dirichletValue right E h (n+1) hh0 hh (Nat.le_succ n)]
    field_simp
  refine ⟨hl,hr,mul_left_cancel₀ hne ?_⟩
  unfold anchorPotential
  rw [mul_sub, mul_sub, lratio, rratio]
  linarith [mul_comm E (f (m+1)), mul_comm v (f (m+1))]

/-- Concrete two-ended version. Each mode is described by its finite-chain eigenvalue,
the two restrictions of its normalized eigenvector, their common anchor amplitude, and
the eigenvalue equation at the anchor. These data give an upper bound. Equality follows
when every regular energy obtained by shooting occurs in the spectrum at the computed potential. -/
theorem two_ended_correlator_integral {ι : Type*} [Fintype ι]
    (left right : ℕ → ℝ) (m n y : ℕ) (hy : y ≤ n+1)
    (val : ℝ → ι → ℝ) (a b : ℝ → ι → ℕ → ℝ)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    (hval : ∀ k, Measurable fun v => val v k)
    (hweight : ∀ k, Measurable fun v => (b v k (n+1))^2)
    (hsimple : ∀ v, Function.Injective (val v))
    (ha0 : ∀ v k, a v k 0 = 0) (hb0 : ∀ v k, b v k 0 = 0)
    (ha : ∀ v k i, i+2 ≤ m+1 → a v k (i+2) = (val v k-left i)*a v k (i+1)-a v k i)
    (hb : ∀ v k i, i+2 ≤ n+1 → b v k (i+2) = (val v k-right i)*b v k (i+1)-b v k i)
    (hsame : ∀ v k, b v k (n+1) = a v k (m+1))
    (hrow : ∀ v k, a v k m + v * a v k (m+1) + b v k n = val v k * a v k (m+1))
    (hnorm : ∀ v k, (∑ i ∈ Finset.range (m+1), (a v k i)^2) + (a v k (m+1))^2 +
                     (∑ i ∈ Finset.range (n+1), (b v k i)^2) = 1) :
    let averaged := ∫⁻ v, g v * ∑ k, ENNReal.ofReal |b v k (n+1) * b v k y|
    let transformed :=
      ∫⁻ E in {E | dirichletValue left E (m+1) ≠ 0 ∧ dirichletValue right E (n+1) ≠ 0},
        g (anchorPotential left right m n E) *
          ENNReal.ofReal |dirichletValue right E y / dirichletValue right E (n+1)|
    averaged ≤ transformed ∧
      ((∀ E, dirichletValue left E (m+1) ≠ 0 → dirichletValue right E (n+1) ≠ 0 →
        ∃ k, val (anchorPotential left right m n E) k = E) → averaged = transformed) := by
  let F := anchorPotential left right m n
  let good := {E | dirichletValue left E (m+1) ≠ 0 ∧ dirichletValue right E (n+1) ≠ 0}
  let S : ι → Set ℝ := fun k => good ∩ {E | val (F E) k = E}
  have hgood : MeasurableSet good :=
    ((measurableSet_eq_fun (measurable_dirichletValue left (m+1)) measurable_const).compl).inter
      ((measurableSet_eq_fun (measurable_dirichletValue right (n+1)) measurable_const).compl)
  have hF : Measurable F :=
    (measurable_id.sub ((measurable_dirichletValue left m).div
      (measurable_dirichletValue left (m+1)))).sub ((measurable_dirichletValue right n).div
      (measurable_dirichletValue right (n+1)))
  have hS : ∀ k, MeasurableSet (S k) := fun k =>
    hgood.inter (measurableSet_eq_fun ((hval k).comp hF) measurable_id)
  have sub : (⋃ k, S k) ⊆ good := Set.iUnion_subset fun _ => Set.inter_subset_left
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) S := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun E hi hj =>
      hij (hsimple (F E) (hi.2.trans hj.2.symm))
  have hinj : ∀ k, Set.InjOn F (S k) := by
    intro k E hE E' hE' hFF
    calc E = val (F E) k := hE.2.symm
         _ = val (F E') k := by rw [hFF]
         _ = E' := hE'.2
  have hvanish : ∀ k, ∀ᵐ v : ℝ, v ∉ F '' S k → (b v k (n+1))^2 = 0 := by
    intro k
    filter_upwards with v
    intro hout
    by_contra hw
    have hne : a v k (m+1) ≠ 0 := by
      intro hz
      exact hw (by simp [hsame v k, hz])
    obtain ⟨hl,hr,hv⟩ := potential_of_nonnodal_mode left right (a v k) (b v k) m n
      (val v k) v (ha0 v k) (hb0 v k) (ha v k) (hb v k) (hsame v k) hne (hrow v k)
    change F (val v k) = v at hv
    exact hout ⟨val v k, ⟨⟨hl,hr⟩, by change val (F (val v k)) k = val v k; rw [hv]⟩,hv⟩
  let J := fun E => 1 + (∑ i ∈ Finset.range (m+1), (dirichletValue left E i)^2) /
      (dirichletValue left E (m+1))^2 +
      (∑ i ∈ Finset.range (n+1), (dirichletValue right E i)^2) /
      (dirichletValue right E (n+1))^2
  let kernel := fun E => g (F E) *
    ENNReal.ofReal |dirichletValue right E y / dirichletValue right E (n+1)|
  have summed : (∫⁻ v, g v * ∑ k, ENNReal.ofReal |b v k (n+1) * b v k y|) =
      ∫⁻ E in ⋃ k, S k, kernel E := by
    apply conditional_correlator_integral right hy val b F J S g hg hval hweight hb0 hb
      hS hdisj _ hinj (fun k E hE => hE.2) _ hvanish
    · intro k E hE
      exact (hasDerivAt_anchorPotential left right m n E hE.1.1 hE.1.2).hasDerivWithinAt
    · intro k E hE
      have hk : val (F E) k = E := hE.2
      rw [hsame (F E) k]
      exact anchor_weight_mul_jacobian left right (a (F E) k) (b (F E) k) m n E
        hE.1.1 hE.1.2 (ha0 _ _) (hb0 _ _) (by simpa [hk] using ha (F E) k)
        (by simpa [hk] using hb (F E) k) (hsame _ _) (hnorm _ _)
  refine ⟨summed.trans_le (lintegral_mono_set sub), ?_⟩
  intro hcover
  have union : (⋃ k, S k) = good := by
    refine Set.Subset.antisymm sub ?_
    intro E hE
    obtain ⟨k,hk⟩ := hcover E hE.1 hE.2
    exact Set.mem_iUnion.mpr ⟨k, hE, hk⟩
  simpa only [union] using summed


end
end AndersonTransfer
