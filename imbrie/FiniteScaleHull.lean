import imbrie.DisjointBoxes
import imbrie.CollarGeometry
import imbrie.HullFromPairs
import imbrie.ext.bounded_rg.LocalWitnessLaw

/-! # Probability of contiguous components of overlapping local rejection windows

The input event at a marked site can be selected after sampling. Its price
and the coordinates read by its finite list of possible witnesses must be
known before sampling. All three disorder channels are included.
-/

noncomputable section
open MBL MeasureTheory ProbabilityTheory BoundedMBL.Multiscale
open scoped ENNReal Classical
namespace ImbrieModel.Multiscale.FiniteScaleHull

def chunk (o : ℤ) (i r : ℕ) (ω : Disorder) (q : Fin 3 × Fin (2*r+1)) : ℝ :=
  (![field ω, transverse ω, bond ω] q.1) (o+i-r+q.2.val)

private theorem chunk_flat (o : ℤ) (i r : ℕ) (w : FlatDisorder) (q : Fin 3 × Fin (2*r+1)) :
    chunk o i r (unfoldChannels w) q = w (q.1,o+i-r+q.2.val) := by
  rcases q with ⟨a,j⟩
  fin_cases a <;> rfl

/-- Select pairwise disjoint spatial witnesses from the run between the
two specified sites. The hypotheses concern only individual witness prices
and the deterministic coverage of the marked site. -/
theorem component_pair {L : ℕ} {ρ : Type*} [Fintype ρ] [Nonempty ρ]
    (P : DisorderLaw) (o : ℤ) (M : Disorder → Finset (Fin L))
    (radius : ρ → ℕ)
    (test : (i : ℕ) → (b : ρ) → Set (Fin 3 × Fin (2*radius b+1) → ℝ))
    (meas : ∀ i b, MeasurableSet (test i b))
    (p : ρ → ℝ≥0∞) (price : ∀ i b, law P (chunk o i (radius b) ⁻¹' test i b) ≤ p b)
    (cover : ∀ ω i, i ∈ M ω → ∃ b, chunk o i.val (radius b) ω ∈ test i.val b)
    (θ : ℝ≥0∞) (hθ : θ ≠ 0) (small : θ ≤ 1) (x y : Fin L) :
    law P {ω | ∃ I ∈ contiguousComponents (M ω), x ∈ I ∧ y ∈ I} ≤
      (θ*(1+∑ b, p b / θ^(4*radius b+1)))^(y.val+1-x.val) := by
  classical
  let S := Finset.Icc x.val y.val
  let E (i : ℕ) (b : ρ) := chunk o i (radius b) ⁻¹' test i b
  let A := {ω | ∃ I ∈ contiguousComponents (M ω), x ∈ I ∧ y ∈ I}
  have marked : ∀ ω ∈ A, ∀ j ∈ S, ∃ b, ω ∈ E j b := by
    rintro ω ⟨I,hI,hx,hy⟩ j hj
    obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hj
    let z : Fin L := ⟨j,up.trans_lt y.isLt⟩
    have inside := (mem_contiguousComponents.mp hI).1
    exact cover ω z (inside.2.1 (inside.2.2 x hx y hy (Finset.mem_Icc.mpr ⟨lo,up⟩)))
  have pack := BoundedRG.HullMoment.local_witness_law (law P) S A E radius p θ hθ small marked
  rw [show y.val+1-x.val = S.card by simp [S,Nat.card_Icc]]
  apply pack
  intro T _ b sep
  let a (i : T) := radius (b i.val)
  let coord (i : T) (q : Fin 3 × Fin (2*a i+1)) : Fin 3 × ℤ :=
    (q.1,o+i.val-a i+q.2.val)
  have inj : Function.Injective (fun q : (i : T) × (Fin 3 × Fin (2*a i+1)) => coord q.1 q.2) := by
    rintro ⟨i,c,j⟩ ⟨l,e,k⟩ eq
    have same : o+i.val-a i+j.val = o+l.val-a l+k.val := congrArg Prod.snd eq
    have il : i=l := by
      by_contra ne
      have ij := sep i.val i.property l.val l.property (fun h => ne (Subtype.ext h))
      change i.val + a i + a l < l.val ∨ l.val + a i + a l < i.val at ij
      have hj := j.isLt
      have hk := k.isLt
      omega
    subst l
    have ce : c=e := congrArg Prod.fst eq
    have jk : j=k := Fin.ext (by omega)
    subst e
    subst k
    rfl
  let flatLaw := Measure.infinitePi fun q : Fin 3 × ℤ => P.marginal (q.2,q.1)
  have ind := independent_chunks P (fun i : T => 2*a i) coord inj
  let B (i : T) := E i.val (b i.val)
  have mchunk (i : ℕ) (r : ℕ) : Measurable (chunk o i r) := by
    apply Measurable.of_eval
    rintro ⟨c,j⟩
    fin_cases c <;> simpa [chunk,field,bond,transverse] using
      (by fun_prop : Measurable (fun ω : Disorder => _))
  have mb (i : T) : MeasurableSet (B i) := (meas ..).preimage (mchunk ..)
  have flat : {ω | ∀ i∈T, ω ∈ E i (b i)} = ⋂ i : T, B i := by
    ext ω
    simp [B]
  rw [flat]
  have pres := measurePreserving_unfoldChannels P
  rw [← pres.measure_preimage ((MeasurableSet.iInter mb).nullMeasurableSet)]
  simp only [Set.preimage_iInter]
  have exactPrice : flatLaw (⋂ i : T, unfoldChannels ⁻¹' B i) =
      ∏ i : T, flatLaw (unfoldChannels ⁻¹' B i) := by
    apply ind.meas_iInter
    intro i
    refine ⟨test i.val (b i.val),meas ..,?_⟩
    ext w
    change (fun q => w (coord i q)) ∈ test i.val (b i.val) ↔
      chunk o i.val (a i) (unfoldChannels w) ∈ test i.val (b i.val)
    simp only [show chunk o i.val (a i) (unfoldChannels w) = fun q => w (coord i q) from
      funext (fun q => chunk_flat o i.val (a i) w q)]
  apply exactPrice.le.trans
  calc
    _ = ∏ i : T, law P (B i) := Finset.prod_congr rfl fun i _ => pres.measure_preimage (mb i).nullMeasurableSet
    _ ≤ ∏ i : T, p (b i.val) := Finset.prod_le_prod fun i _ => price i.val _
    _ = _ := Finset.prod_coe_sort T (fun i => p (b i))

/-- The packing price gives the anchored log-squared hull estimate with
explicit constants. A long component may consist entirely of short windows. -/
theorem anchored {L : ℕ} {ρ : Type*} [Fintype ρ] [Nonempty ρ]
    (P : DisorderLaw) (o : ℤ) (M : Disorder → Finset (Fin L)) (radius : ρ → ℕ)
    (test : (i : ℕ) → (b : ρ) → Set (Fin 3 × Fin (2*radius b+1) → ℝ))
    (meas : ∀ i b, MeasurableSet (test i b)) (p : ρ → ℝ≥0∞)
    (price : ∀ i b, law P (chunk o i (radius b) ⁻¹' test i b) ≤ p b)
    (cover : ∀ ω i, i ∈ M ω → ∃ b, chunk o i.val (radius b) ω ∈ test i.val b)
    (θ : ℝ≥0∞) (hθ : θ ≠ 0) (small : θ ≤ 1) {a : ℝ} (ha : 0 < a)
    (room : θ*(1+∑ b, p b / θ^(4*radius b+1)) ≤ ENNReal.ofReal (Real.exp (-5*a)))
    (i : Fin L) (m : ℕ) :
    law P {ω | ∃ I ∈ contiguousComponents (M ω), NearHull i I ∧ m ≤ I.card} ≤
      ENNReal.ofReal ((10*Real.exp (9/(2*a)))*Real.exp (-(a/6)*(1+Real.log (1+(m:ℝ))^2))) := by
  apply le_trans (nearHull_law_of_pairs (law P) (fun ω => contiguousComponents (M ω))
    ha (F := 1) zero_le_one ?_ i m) (by simp)
  intro x y xy
  let d := y.val-x.val
  have n : y.val+1-x.val = d+1 := by dsimp only [d]; omega
  have h := (component_pair P o M radius test meas p price cover θ hθ small x y).trans
    (pow_le_pow_left' room _)
  rw [n, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul] at h
  simp only [one_mul]
  apply h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  let z := 1+(d:ℝ)
  have hz : 1 ≤ z := by exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have lognn := Real.log_nonneg hz
  have root := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (zero_lt_one.trans_le hz))
  rw [Real.log_sqrt (zero_le_one.trans hz)] at root
  have ls : Real.log z ≤ 2*Real.sqrt z := by linarith
  have bill : 1+Real.log z^2 ≤ 5*z := by
    nlinarith only [pow_le_pow_left₀ lognn ls 2, Real.sq_sqrt (zero_le_one.trans hz),hz]
  have final := mul_le_mul_of_nonneg_left bill ha.le
  change ((d+1:ℕ):ℝ)*(-5*a) ≤ -a*(1+Real.log z^2)
  push_cast
  dsimp [z] at final
  linarith

/-- Finite-coordinate test for a first resonant site within distance R.
The extra coordinate on the left supplies its exterior bond. -/
def oldTest (ε : ℝ) (R : ℕ) : Set (Fin 3 × Fin (2*(R+1)+1) → ℝ) :=
  {v | ∃ k : Fin (2*R+1), ∃ q : Neighbors,
    let j : Fin (2*(R+1)+1) := ⟨k.val+1,by omega⟩
    let l : Fin (2*(R+1)+1) := ⟨k.val,by omega⟩
    |2*(v (0,j)+(v (2,l)*spinSign q.1 + v (2,j)*spinSign q.2))| < ε}

theorem measurable_oldTest (ε : ℝ) (R : ℕ) : MeasurableSet (oldTest ε R) := by
  unfold oldTest
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun q => measurableSet_lt (by fun_prop) measurable_const

theorem oldTest_iff (ε : ℝ) (R : ℕ) (o : ℤ) (i : ℕ) (ω : Disorder) :
    chunk o i (R+1) ω ∈ oldTest ε R ↔
      ∃ k : Fin (2*R+1), SiteResonant ε ω (o+i-R+k.val) := by
  apply exists_congr
  intro k
  apply exists_congr
  intro q
  simp [chunk,neighborShift,flipWindow,field,bond]
  rw [show o+(i:ℤ)-((R:ℤ)+1)+(k.val+1) = o+i-R+k.val by ring,
    show o+(i:ℤ)-((R:ℤ)+1)+k.val = o+i-R+k.val-1 by ring]

theorem oldTest_price (P : DisorderLaw) (ε : ℝ) (R : ℕ) (o : ℤ) (i : ℕ) :
    law P (chunk o i (R+1) ⁻¹' oldTest ε R) ≤
      (2*R+1:ℕ) * (4*((P.densityBound:ℝ≥0∞)*ENNReal.ofReal ε)) := by
  let e (k : Fin (2*R+1)) := {ω | SiteResonant ε ω (o+i-R+k.val)}
  have eq : chunk o i (R+1) ⁻¹' oldTest ε R = ⋃ k, e k := by
    ext ω
    simpa only [Set.mem_preimage,Set.mem_iUnion,e,Set.mem_ofPred_eq] using oldTest_iff ε R o i ω
  rw [eq]
  apply (measure_iUnion_fintype_le ..).trans
  apply (Finset.sum_le_sum (g := fun _ => 4*((P.densityBound:ℝ≥0∞)*ENNReal.ofReal ε)) ?_).trans_eq
  · simp
  · intro k _
    simpa [e] using law_sites_resonant_le P {o+i-R+(k.val:ℤ)} ε

/-- The mask after any deterministic enlargement R of the original resonances.
This handles accumulated growth in the absence of new resonant marks. -/
def oldMask (ε : ℝ) (o : ℤ) (L R : ℕ) (ω : Disorder) : Finset (Fin L) :=
  Finset.univ.filter fun i => ∃ j : Fin L, SiteResonant ε ω (o+(j.val:ℤ)) ∧ i ∈ ball j R

theorem oldMask_covered (ε : ℝ) (R : ℕ) (o : ℤ) {L : ℕ} (ω : Disorder) (i : Fin L)
    (hi : i ∈ oldMask ε o L R ω) : chunk o i.val (R+1) ω ∈ oldTest ε R := by
  obtain ⟨j,bad,near⟩ := (Finset.mem_filter.mp hi).2
  simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at near
  apply (oldTest_iff ..).mpr
  let k : Fin (2*R+1) := ⟨j.val+R-i.val,by omega⟩
  exact ⟨k, (show o+(i.val:ℤ)-R+k.val = o+j.val by dsimp [k]; omega) ▸ bad⟩

/-- The anchored price for the physical first marks after widening by any
total radius R, uniform in box origin and length. -/
theorem oldMask_anchored (P : DisorderLaw) (ε : ℝ) (o : ℤ) {L : ℕ} (R : ℕ)
    (θ : ℝ≥0∞) (hθ : θ ≠ 0) (small : θ ≤ 1) {a : ℝ} (ha : 0 < a)
    (room : θ*(1+((2*R+1:ℕ):ℝ≥0∞)*(4*((P.densityBound:ℝ≥0∞)*ENNReal.ofReal ε)) /
      θ^(4*(R+1)+1)) ≤ ENNReal.ofReal (Real.exp (-5*a))) (i : Fin L) (m : ℕ) :
    law P {ω | ∃ I ∈ contiguousComponents (oldMask ε o L R ω), NearHull i I ∧ m ≤ I.card} ≤
      ENNReal.ofReal ((10*Real.exp (9/(2*a)))*Real.exp (-(a/6)*(1+Real.log (1+(m:ℝ))^2))) := by
  apply anchored P o _ (fun _ : Unit => R+1) (fun _ _ => oldTest ε R)
    (fun _ _ => measurable_oldTest ..) (fun _ => _) (fun j _ => oldTest_price P ε R o j)
    (fun ω j hj => ⟨(),oldMask_covered ε R o ω j hj⟩) θ hθ small ha _ i m
  simpa using room

end ImbrieModel.Multiscale.FiniteScaleHull
