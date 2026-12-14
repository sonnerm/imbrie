import imbrie.FirstOverlapLaw
import imbrie.FiniteScaleRates
import imbrie.TerminalTruncation

/-! # Buffered physical first-trial hulls and their behavior on clear field fibres -/

noncomputable section
open MBL MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical ENNReal
namespace ImbrieModel.Multiscale.FirstPaddedHull
open FiniteScaleHull FirstRemainderTrial

/-- All possible positions of a short disorder chunk inside its padded chunk. -/
def slice (r d : ℕ) (j : Fin (2*d+1)) (v : Fin 3 × Fin (2*(r+d)+1) → ℝ)
    (q : Fin 3 × Fin (2*r+1)) : ℝ :=
  v (q.1, ⟨j.val+q.2.val, by have := j.isLt; have := q.2.isLt; omega⟩)

theorem slice_chunk (r d : ℕ) (j : Fin (2*d+1)) (o : ℤ) (i : ℕ) (ω : Disorder) :
    slice r d j (chunk o i (r+d) ω) = chunk (o-d+j.val) i r ω := by
  funext q
  simp only [slice,chunk,Nat.cast_add]
  exact congrArg (![field ω, transverse ω, bond ω] q.1) (by ring)

def shifted (r d : ℕ) (A : Set (Fin 3 × Fin (2*r+1) → ℝ)) :=
  ⋃ j : Fin (2*d+1), slice r d j ⁻¹' A

theorem shifted_measurable {r d : ℕ} {A : Set (Fin 3 × Fin (2*r+1) → ℝ)}
    (mA : MeasurableSet A) : MeasurableSet (shifted r d A) :=
  MeasurableSet.iUnion fun _ => mA.preimage (Measurable.of_eval fun _ => measurable_pi_apply _)

theorem shifted_price (P : DisorderLaw) (r d : ℕ) (A : Set (Fin 3 × Fin (2*r+1) → ℝ))
    (p : ℝ≥0∞) (cost : ∀ (o : ℤ) (i : ℕ), law P (chunk o i r ⁻¹' A) ≤ p) (o : ℤ) (i : ℕ) :
    law P (chunk o i (r+d) ⁻¹' shifted r d A) ≤ (2*d+1:ℕ)*p := by
  rw [shifted,Set.preimage_iUnion]
  apply (measure_iUnion_fintype_le ..).trans
  apply (Finset.sum_le_sum (g := fun _ => p) ?_).trans_eq
  · simp [nsmul_eq_mul]
  · intro j _
    have eq : chunk o i (r+d) ⁻¹' (slice r d j ⁻¹' A) = chunk (o-d+j.val) i r ⁻¹' A := by
      ext ω
      simp only [Set.mem_preimage,slice_chunk]
    rw [eq]
    exact cost _ _

theorem pad_cover {L r : ℕ} (o : ℤ) (M : Disorder → Region L) (d : ℕ)
    (A : Set (Fin 3 × Fin (2*r+1) → ℝ))
    (cover : ∀ ω i, i ∈ M ω → chunk o i.val r ω ∈ A)
    (ω : Disorder) (i : Fin L) (hit : i ∈ pad d (M ω)) :
    chunk o i.val (r+d) ω ∈ shifted r d A := by
  obtain ⟨j,hj,near⟩ := Finset.mem_biUnion.mp hit
  simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at near
  let k : Fin (2*d+1) := ⟨j.val+d-i.val,by omega⟩
  have eq : o-d+k.val+i.val = o+j.val := by dsimp [k]; omega
  apply Set.mem_iUnion.mpr ⟨k,?_⟩
  change slice r d k (chunk o i.val (r+d) ω) ∈ A
  rw [slice_chunk]
  have same : chunk (o-d+k.val) i.val r ω = chunk o j.val r ω := by
    funext q
    simp only [chunk,eq]
  rw [same]
  exact cover ω j hj

def test (t : ℝ) (w : ℕ) := oldTest (Real.exp (-t/20)) (w+1) ∪
  gapTest (w+2) (widened t (Real.exp (-t/100)) w)

/-- The cost of covering every possible anchor within the terminal buffer. -/
def threshold (P : DisorderLaw) (w d : ℕ) : ℝ :=
  max (trialThreshold P w) (max (200*Real.log (max 1 (((2*d+1:ℕ):ℝ)*trialCount P w)))
    (400*((4*((w+2)+d)+1:ℕ):ℝ)*Real.log 2))

theorem padded_law (P : DisorderLaw) (t : ℝ) (w d : ℕ) (cold : threshold P w d ≤ t)
    (o : ℤ) {L : ℕ} (M : Disorder → Region L)
    (cover : ∀ ω i, i ∈ M ω → chunk o i.val (w+2) ω ∈ test t w) (i : Fin L) (m : ℕ) :
    let a := t/(2000*((4*((w+2)+d)+1:ℕ):ℝ))
    law P {ω | ∃ I ∈ TerminalTruncation.enlargedPaid d (contiguousComponents (M ω)),
      NearHull i I ∧ m ≤ I.card} ≤
      ENNReal.ofReal ((10*Real.exp (9/(2*a)))*Real.exp (-(a/6)*(1+Real.log (1+(m:ℝ))^2))) := by
  intro a
  have old := (le_max_left ..).trans cold
  have ht : 1000 ≤ t := (le_max_left ..).trans old
  have tp : 0 < t := by linarith
  have extra := (le_max_right ..).trans cold
  let N : ℝ := (2*d+1:ℕ)
  let C := N*trialCount P w
  have high : 200*Real.log (max 1 C) ≤ t := (le_max_left ..).trans extra
  have count : C ≤ Real.exp (t/200) := by
    apply (le_max_right 1 _).trans
    rw [← Real.exp_log (show 0 < max 1 C from zero_lt_one.trans_le (le_max_left ..))]
    exact Real.exp_le_exp.mpr (by linarith)
  let price := trialPrice P t (Real.exp (-t/100)) w
  have cost : ∀ (z : ℤ) (j : ℕ), law P (chunk z j (w+2) ⁻¹' test t w) ≤ price := by
    intro z j
    rw [test,Set.preimage_union]
    exact (measure_union_le ..).trans (add_le_add (oldTest_price ..) (gapTest_price ..))
  let total : ℝ≥0∞ := (2*d+1:ℕ)*price
  have bill : total ≤ ENNReal.ofReal (Real.exp (-t/200)) := by
    apply (mul_le_mul_right (price_count P w tp.le (le_refl _)) ((2*d+1:ℕ):ℝ≥0∞)).trans
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← mul_assoc]
    apply ENNReal.ofReal_le_ofReal
    apply (mul_le_mul_of_nonneg_right count (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_add]
    congr 1
    ring
  let R := (w+2)+d
  let D := ((4*R+1:ℕ):ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  let θ := ENNReal.ofReal (Real.exp (-t/(200*D)))
  simp_rw [TerminalTruncation.enlargedPaid_of_mask]
  apply anchored P o _ (fun _ : Unit => R) (fun _ _ => shifted (w+2) d (test t w))
    (fun _ _ => shifted_measurable ((measurable_oldTest ..).union (measurable_gapTest ..)))
    (fun _ => total) (fun j _ => shifted_price P _ d _ price cost o j)
    (fun ω j h => ⟨(),pad_cover o M d _ cover ω j h⟩) θ
    (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)) ?_ (by dsimp [a]; positivity) ?_ i m
  · apply (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr tp.le) (by positivity)))).trans_eq
    simp
  · simpa only [Finset.univ_unique,Finset.sum_singleton] using
      packing_room R tp total bill ((le_max_right ..).trans extra)

/-- The actual second-trial hull law survives any fixed terminal padding. -/
theorem physical (P : DisorderLaw) {γ t : ℝ} {L n : ℕ} {o : ℤ}
    (x : ScaleClass P γ t (firstPrices t (firstFrameFactor t)) o L 1)
    (energy : x.energy = firstInstalledEnergy γ (Real.exp (-t/20)) o)
    (paid : x.paid = firstCollarComponents (Real.exp (-t/20)) o L)
    (cutoff : n ≤ 4) (d : ℕ) (cold : threshold P (n+2) d ≤ t) (i : Fin L) (m : ℕ) :
    let ht : 1000 ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans cold)
    let F := family x energy paid ht n cutoff
    let a := t/(2000*((4*(((n+2)+2)+d)+1:ℕ):ℝ))
    law P {ω | ∃ I ∈ TerminalTruncation.enlargedPaid d (F.closedPaid ω), NearHull i I ∧ m ≤ I.card} ≤
      ENNReal.ofReal ((10*Real.exp (9/(2*a)))*Real.exp (-(a/6)*(1+Real.log (1+(m:ℝ))^2))) :=
  padded_law P t (n+2) d cold o _ (FirstOverlapLaw.family_cover x energy paid _ cutoff) i m

/-- Paying the entire disorder footprint of each positive local test gives
a hull selection that is constant along every two-ended clear fibre. -/
def marks (t : ℝ) (w : ℕ) (o : ℤ) (L : ℕ) (ω : Disorder) : Region L :=
  Finset.univ.filter (fun i => chunk o i.val (w+2) ω ∈ test t w)

theorem stable_on_clear (t : ℝ) (w : ℕ) (o : ℤ) {L : ℕ} (i : Fin L)
    (d : ℕ) (buffer : w+2 ≤ d) (ω : Disorder) (x y : ℝ) :
    let B := fun z => contiguousComponents (pad d (marks t w o L z))
    let f := vary ω (o+i.val)
    Clear (B (f x)) i → Clear (B (f y)) i → B (f x) = B (f y) := by
  intro B f hx hy
  suffices eq : marks t w o L (f x) = marks t w o L (f y) by
    change contiguousComponents (pad d _) = contiguousComponents (pad d _)
    rw [eq]
  have away (z : ℝ) (clear : Clear (B (f z)) i) (j : Fin L) (hj : j ∈ marks t w o L (f z)) :
      i ∉ ball j d := by
    intro inside
    obtain ⟨I,hi,hI⟩ := contiguousComponents_cover (M := pad d (marks t w o L (f z)))
      (Finset.mem_biUnion.mpr ⟨j,hj,inside⟩)
    exact clear I hi hI
  ext j
  by_cases near : i ∈ ball j d
  · exact iff_of_false (fun hj => away x hx j hj near) (fun hj => away y hy j hj near)
  · have same : chunk o j.val (w+2) (f x) = chunk o j.val (w+2) (f y) := by
      funext ⟨a,k⟩
      have different : o+(j.val:ℤ)-((w+2:ℕ):ℤ)+k.val ≠ o+i.val := by
        have hk := k.isLt
        simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at near
        omega
      push_cast at different
      fin_cases a <;> simp [chunk,f,vary,field,transverse,bond,Function.update_of_ne different]
    simp only [marks,Finset.mem_filter,Finset.mem_univ,true_and,same]

theorem stable_mask_law (P : DisorderLaw) (t : ℝ) (w d : ℕ) (cold : threshold P w d ≤ t)
    (o : ℤ) {L : ℕ} (i : Fin L) (m : ℕ) :
    let a := t/(2000*((4*((w+2)+d)+1:ℕ):ℝ))
    law P {ω | ∃ I ∈ contiguousComponents (pad d (marks t w o L ω)), NearHull i I ∧ m ≤ I.card} ≤
      ENNReal.ofReal ((10*Real.exp (9/(2*a)))*Real.exp (-(a/6)*(1+Real.log (1+(m:ℝ))^2))) := by
  simpa only [TerminalTruncation.enlargedPaid_of_mask] using
    padded_law P t w d cold o (marks t w o L) (fun _ _ h => (Finset.mem_filter.mp h).2) i m

/-- Maximum local-test price threshold through the given level, including
its terminal padding. The widths and radii may both grow with level. -/
def prefixThreshold (P : DisorderLaw) (width padding : ℕ → ℕ) : ℕ → ℝ
  | 0 => threshold P (width 0) (padding 0)
  | k+1 => max (prefixThreshold P width padding k) (threshold P (width (k+1)) (padding (k+1)))

theorem threshold_le_prefix (P : DisorderLaw) (width padding : ℕ → ℕ) {j k : ℕ} (le : j ≤ k) :
    threshold P (width j) (padding j) ≤ prefixThreshold P width padding k := by
  induction k with
  | zero =>
    have eq : j = 0 := by omega
    subst j
    rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · subst j
      exact le_max_right ..
    · exact (ih (Nat.le_of_lt_succ lt)).trans (le_max_left ..)

/-- The last rate-admissible level for which every preceding spatial
window and buffer also meets its own temperature threshold. -/
def last (P : DisorderLaw) (width padding : ℕ → ℕ) (a b t : ℝ) :=
  Nat.findGreatest (fun k => prefixThreshold P width padding k ≤ t) (FiniteScaleRates.lastScale a b t)

theorem last_le_rate (P : DisorderLaw) (width padding : ℕ → ℕ) (a b t : ℝ) :
    last P width padding a b t ≤ FiniteScaleRates.lastScale a b t := Nat.findGreatest_le _

theorem threshold_at_last (P : DisorderLaw) (width padding : ℕ → ℕ) {a b t : ℝ}
    (start : threshold P (width 0) (padding 0) ≤ t) {k : ℕ} (hk : k ≤ last P width padding a b t) :
    threshold P (width k) (padding k) ≤ t :=
  (threshold_le_prefix P width padding hk).trans
    (Nat.findGreatest_spec (P := fun j => prefixThreshold P width padding j ≤ t)
      (Nat.zero_le (FiniteScaleRates.lastScale a b t)) (show prefixThreshold P width padding 0 ≤ t from start))

theorem tendsto_last (P : DisorderLaw) (width padding : ℕ → ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto (last P width padding a b) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.mpr
  intro k
  filter_upwards [Filter.tendsto_atTop.mp (FiniteScaleRates.tendsto_lastScale ha hb) k,
    Filter.eventually_ge_atTop (prefixThreshold P width padding k)] with t rate cold
  exact Nat.le_findGreatest rate cold

end ImbrieModel.Multiscale.FirstPaddedHull

