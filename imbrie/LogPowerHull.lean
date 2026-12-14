import imbrie.FrozenEpochHull

/-! # Finite-coordinate mark certificates for log-power epochs -/

noncomputable section
open Filter MBL MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical ENNReal

namespace ImbrieModel.Multiscale.LogPowerHull
open FiniteScaleHull

variable {P : DisorderLaw} {o : ℤ} {L : ℕ}

/-- Every marked site has a local, measurable disorder certificate, with
one radius and one probability bound over the box. -/
structure LocalMarks (P : DisorderLaw) (o : ℤ) (L : ℕ) where
  mask : Disorder → Region L
  radius : ℕ
  cost : ℝ≥0∞
  measurable_mem : ∀ i : Fin L, MeasurableSet {ω | i ∈ mask ω}
  reads : ∀ (i : Fin L) (ω ω' : Disorder), chunk o i.val radius ω = chunk o i.val radius ω' →
    (i ∈ mask ω ↔ i ∈ mask ω')
  price : ∀ i : Fin L, law P {ω | i ∈ mask ω} ≤ cost

/-- Agreement on an enclosing chunk implies equality on any smaller
window wholly inside it. -/
theorem chunk_eq_of_near {o : ℤ} {a b r R d : ℕ} {ω ω' : Disorder}
    (h : chunk o a R ω = chunk o a R ω') (lo : a ≤ b+d) (hi : b ≤ a+d)
    (size : d+r ≤ R) : chunk o b r ω = chunk o b r ω' := by
  funext ⟨c,k⟩
  let z : ℤ := o+b-r+k.val
  have hk := k.isLt
  have eq := FrozenEpoch.chunk_eq_coord h (z := z) (by dsimp [z]; omega) (by dsimp [z]; omega)
  fin_cases c
  · exact eq.1
  · exact eq.2.1
  · exact eq.2.2

/-- Zero padding leaves the mark set unchanged. -/
theorem pad_zero (M : Region L) : BoundedMBL.pad 0 M = M := by
  ext j
  simp only [BoundedMBL.pad,Finset.mem_biUnion]
  constructor
  · rintro ⟨k,hk,hj⟩
    have eq : k = j := by
      simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and,Nat.add_zero] at hj
      exact Fin.ext (Nat.le_antisymm hj.1 hj.2)
    exact eq ▸ hk
  · intro hj
    exact ⟨j,hj,by simp [ball]⟩

namespace LocalMarks

/-- The empty mark set carries zero probability and needs no coordinates. -/
def empty (P : DisorderLaw) (o : ℤ) (L : ℕ) : LocalMarks P o L where
  mask := fun _ => ∅
  radius := 0
  cost := 0
  measurable_mem := by intro i; simp
  reads := by intros; exact Iff.rfl
  price := by intro i; simp

/-- A bare finite-order mask keeps its actual anchors, even though the price
can be supplied by one common enclosing-box test. -/
def bare (P : DisorderLaw) (o : ℤ) (L w : ℕ) (t : ℝ) (p : ℝ≥0∞)
    (price : ∀ i : Fin L, law P {ω | i ∈ FiniteOrderHull.marks w t o L ω} ≤ p) : LocalMarks P o L where
  mask := FiniteOrderHull.marks w t o L
  radius := w+2
  cost := p
  measurable_mem := by
    intro i
    simp only [FiniteOrderHull.marks,Finset.mem_filter,Finset.mem_univ,true_and,Set.ofPred_exists,Set.ofPred_and]
    apply MeasurableSet.iUnion
    intro r
    exact (MeasurableSet.const _).inter
      ((measurable_gapTest ..).preimage (FrozenEpoch.measurable_chunk ..))
  reads := by
    intro i ω ω' h
    simp only [FiniteOrderHull.marks,Finset.mem_filter,Finset.mem_univ,true_and]
    apply exists_congr
    intro r
    exact and_congr_right (fun hr => by
      rw [chunk_eq_of_near (d := 0) h (by omega) (by omega) (by omega)])
  price := price

/-- Combine distinct types of witnesses, paying the sum of their prices. -/
def union (A B : LocalMarks P o L) : LocalMarks P o L where
  mask := fun ω => A.mask ω ∪ B.mask ω
  radius := max A.radius B.radius
  cost := A.cost+B.cost
  measurable_mem := by
    intro i
    simp only [Finset.mem_union,Set.ofPred_or]
    exact (A.measurable_mem i).union (B.measurable_mem i)
  reads := by
    intro i ω ω' eq
    simp only [Finset.mem_union]
    exact or_congr (A.reads i ω ω' (chunk_eq_of_near (d := 0) eq (by omega) (by omega) (by omega)))
      (B.reads i ω ω' (chunk_eq_of_near (d := 0) eq (by omega) (by omega) (by omega)))
  price := by
    intro i
    simp only [Finset.mem_union,Set.ofPred_or]
    exact (measure_union_le ..).trans (add_le_add (A.price i) (B.price i))

/-- Enlarging a mark by `d` reads a larger chunk and pays at most `2d+1`
possible original centers. -/
def pad (A : LocalMarks P o L) (d : ℕ) : LocalMarks P o L where
  mask := fun ω => BoundedMBL.pad d (A.mask ω)
  radius := A.radius+d
  cost := (2*d+1:ℕ)*A.cost
  measurable_mem := FrozenEpoch.meas_pad d A.mask A.measurable_mem
  reads := by
    intro i ω ω' h
    simp only [BoundedMBL.pad,Finset.mem_biUnion]
    apply exists_congr
    intro j
    by_cases near : i ∈ ball j d
    · have dist := near
      simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at dist
      have small := chunk_eq_of_near (r := A.radius) h dist.2 dist.1 (by omega)
      simp only [near,and_true,A.reads j ω ω' small]
    · simp [near]
  price := FrozenEpoch.law_pad_site P d A.mask A.cost A.price

/-- The connected components of the marked mask are the paid hulls. -/
def paid (A : LocalMarks P o L) (ω : Disorder) : Hulls L := contiguousComponents (A.mask ω)

theorem clear_iff (A : LocalMarks P o L) (i : Fin L) (ω : Disorder) :
    Clear (A.paid ω) i ↔ i ∉ A.mask ω := by
  constructor
  · intro h mem
    obtain ⟨I,hI,hmem⟩ := contiguousComponents_cover mem
    exact h I hI hmem
  · intro h I hI hmem
    exact h ((mem_contiguousComponents.mp hI).1.2.1 hmem)

theorem measurable_clear (A : LocalMarks P o L) (i : Fin L) :
    MeasurableSet {ω | Clear (A.paid ω) i} := by
  have eq : {ω | Clear (A.paid ω) i} = {ω | i ∈ A.mask ω}ᶜ := Set.ext fun ω => A.clear_iff i ω
  rw [eq]
  exact (A.measurable_mem i).compl

/-- This estimate has constants independent of both the number of preceding
epochs and the coordinate radius. Only the cold threshold uses those data. -/
theorem law_paid (A : LocalMarks P o L) {z : ℝ}
    (cold : LogCubedHullRates.footprintCost A.radius ≤ z)
    (budget : A.cost ≤ ENNReal.ofReal (Real.exp (-z))) (i : Fin L) (m : ℕ) :
    law P {ω | ∃ I ∈ A.paid ω, NearHull i I ∧ m ≤ I.card} ≤
      ENNReal.ofReal ((10*Real.exp (9/2))*Real.exp (-(1/6)*(1+Real.log (1+(m:ℝ))^2))) := by
  have h := FrozenEpoch.law_padded_mask_of_coords P o A.mask 0 A.radius A.measurable_mem cold A.cost
    A.price (by simpa using budget) (fun i ω ω' eq => by simpa only [pad_zero] using A.reads i ω ω' eq) i m
  simpa only [paid,pad_zero] using h

end LocalMarks

/-- For each fixed polynomial coordinate radius, one positive exponential
site price pays the same hull constants. -/
theorem eventually_footprint_budget {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) (n : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ r : ℕ, (r:ℝ) ≤ C*t^n → LogCubedHullRates.footprintCost r ≤ ρ*t := by
  filter_upwards [eventually_ge_atTop (max 1 (max (144*(1+2*Real.log (4*C+1)^2)/ρ)
    ((4608*(n:ℝ)^2/ρ)^2)))] with t ht r hr
  exact LogCubedHullRates.footprint_le_of_polynomial hC hρ n ht hr

end ImbrieModel.Multiscale.LogPowerHull
