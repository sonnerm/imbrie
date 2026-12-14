import imbrie.ext.bounded_mbl.BondHistory
import imbrie.ext.bounded_mbl.ResonanceHistory

/-! # Probability of a resonant collar tree through a prescribed bond -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace BoundedMBL.BondHistory

/-- A history of span at least `s` covering `i`. The leaf set must pass `marked`.
Gaps between children carry no probability cost. -/
def largeHull (marked : Finset ℕ → Set Disorder) (κ : ℝ) (i s : ℕ) : Set Disorder :=
  {ω | ∃ (t : BinaryTree ℕ) (o : ℕ), Fits κ t ∧ o ≤ i ∧ i < o + span t ∧
    s ≤ span t ∧ ω ∈ marked (bonds t o)}

/-- The integer collar on each side of a hull with physical span `n`. -/
def hullPadding (κ : ℝ) (n : ℕ) : ℕ := ⌊κ*n⌋₊

/-- A site in the padded hull. The tested radius is the padded span, including
both collars. The underlying failed-box leaves are unchanged. -/
def collaredHull (marked : Finset ℕ → Set Disorder) (κ : ℝ) (i s : ℕ) : Set Disorder :=
  {ω | ∃ (t : BinaryTree ℕ) (o : ℕ), Fits κ t ∧ o ≤ i+hullPadding κ (span t) ∧
    i < o+span t+hullPadding κ (span t) ∧ s ≤ span t+2*hullPadding κ (span t) ∧ ω ∈ marked (bonds t o)}

theorem largeHull_subset_collaredHull (marked : Finset ℕ → Set Disorder) (κ : ℝ) (i s : ℕ) :
    largeHull marked κ i s ⊆ collaredHull marked κ i s := by
  rintro ω ⟨t,o,ht,hl,hr,hs,hm⟩
  exact ⟨t,o,ht,by omega,by omega,by omega,hm⟩

private def atSize (marked : Finset ℕ → Set Disorder) (i n : ℕ) : Set Disorder :=
  ⋃ p ∈ (candidates i n).filter (fun p => p.1.numNodes = n),
    marked (bonds p.1 p.2)

/-- Cost of all shapes, gap placements and translations with exactly `n+1` leaves. -/
private theorem law_atSize_le {marked : Finset ℕ → Set Disorder} {q : ℝ≥0∞}
    (hmarks : ∀ S, law (marked S) ≤ q^S.card) (i n : ℕ) :
    law (atSize marked i n) ≤ q * (32 * q)^n := by
  let S := (candidates i n).filter fun p => p.1.numNodes = n
  have hc : (S.card : ℝ≥0∞) ≤ (32 : ℝ≥0∞)^n := by
    exact_mod_cast (Finset.card_filter_le ..).trans (candidates_card i n)
  calc
    _ ≤ ∑ p ∈ S, law (marked (bonds p.1 p.2)) := measure_biUnion_finset_le ..
    _ ≤ ∑ _p ∈ S, q^(n+1) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hn := (Finset.mem_filter.mp hp).2
      simpa only [card_bonds, BinaryTree.numLeaves_eq_numNodes_succ, hn] using
        hmarks (bonds p.1 p.2)
    _ = (S.card : ℝ≥0∞)*q^(n+1) := by simp [nsmul_eq_mul]
    _ ≤ (32 : ℝ≥0∞)^n * q^(n+1) := by gcongr
    _ = _ := by rw [mul_pow, pow_succ]; ac_rfl

private def paddedSize (marked : Finset ℕ → Set Disorder) (i n : ℕ) : Set Disorder :=
  atSize marked (i-(n+1)^2) n ∪ atSize marked i n ∪ atSize marked (i+(n+1)^2) n

private theorem law_paddedSize_le {marked : Finset ℕ → Set Disorder} {q : ℝ≥0∞}
    (hmarks : ∀ S, law (marked S) ≤ q^S.card) (i n : ℕ) :
    law (paddedSize marked i n) ≤ (3*q)*(32*q)^n := by
  refine (measure_union_le ..).trans ((add_le_add (measure_union_le ..) le_rfl).trans ?_)
  exact (add_le_add (add_le_add (law_atSize_le hmarks _ n) (law_atSize_le hmarks i n))
    (law_atSize_le hmarks _ n)).trans_eq (by ring)

private theorem law_hull_of_cost {marked : Finset ℕ → Set Disorder} {q : ℝ≥0∞} {κ : ℝ}
    (hmarks : ∀ S, law (marked S) ≤ q^S.card) (hq : q ≤ ENNReal.ofReal (1/64))
    (hκ1 : κ ≤ 1) (i N : ℕ) (event : Set Disorder)
    (witness : ∀ ω ∈ event, ∃ (t : BinaryTree ℕ) (o : ℕ), Fits κ t ∧ o ≤ i+span t ∧
      i < o+2*span t ∧ N ≤ t.numLeaves ∧ ω ∈ marked (bonds t o)) :
    law event ≤ (2 : ℝ≥0∞)⁻¹^N := by
  let k := N-1
  have hrate : 32*q ≤ (2 : ℝ≥0∞)⁻¹ := by
    calc
      _ ≤ ENNReal.ofReal (32 * (1/64)) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; gcongr
      _ = _ := by norm_num [ENNReal.ofReal_div_of_pos]
  have hsub : event ⊆ ⋃ j : ℕ, paddedSize marked i (k+j) := by
    intro ω hω
    obtain ⟨t,o,ht,ho,hi,hn,hw⟩ := witness ω hω
    have cap := span_le_sq t ht hκ1
    simp only [BinaryTree.numLeaves_eq_numNodes_succ] at hn cap
    have heq : k + (t.numNodes-k) = t.numNodes := by dsimp [k]; omega
    refine Set.mem_iUnion.mpr ⟨t.numNodes-k, ?_⟩
    rw [heq]
    let m := (t.numNodes+1)^2
    have hit (j : ℕ) (left : o ≤ j) (right : j < o+m) : ω ∈ atSize marked j t.numNodes := by
      refine Set.mem_iUnion₂.mpr ⟨(t,o),Finset.mem_filter.mpr ⟨mem_candidates_of_offset ht hκ1 left ?_,rfl⟩,hw⟩
      simpa only [BinaryTree.numLeaves_eq_numNodes_succ,m] using right
    change span t ≤ m at cap
    by_cases hleft : i < o
    · exact Or.inr (hit (i+m) (by omega) (by omega))
    by_cases hright : i < o+m
    · exact Or.inl (Or.inr (hit i (by omega) hright))
    · exact Or.inl (Or.inl (hit (i-m) (by omega) (by omega)))
  have htail : law event ≤ (3*q) * (2 : ℝ≥0∞)⁻¹^k * 2 := by
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    calc
      _ ≤ ∑' j : ℕ, (3*q) * ((2 : ℝ≥0∞)⁻¹ ^ (k+j)) := by
        apply ENNReal.tsum_le_tsum
        intro j
        exact (law_paddedSize_le hmarks i (k+j)).trans (mul_le_mul_right (pow_le_pow_left' hrate _) (3*q))
      _ = _ := by
        simp only [pow_add, ← mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  have hsmall : (3*q)*2 ≤ (2 : ℝ≥0∞)⁻¹ := by
    calc
      _ ≤ ENNReal.ofReal (3*(1/64) * 2) := by
        rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]; gcongr
      _ ≤ ENNReal.ofReal (1/2) := ENNReal.ofReal_le_ofReal (by norm_num)
      _ = _ := by norm_num [ENNReal.ofReal_div_of_pos]
  calc
    _ ≤ _ := htail
    _ = (2 : ℝ≥0∞)⁻¹^k * ((3*q)*2) := by ac_rfl
    _ ≤ (2 : ℝ≥0∞)⁻¹^(k+1) := by rw [pow_succ]; gcongr
    _ ≤ _ := pow_le_pow_right_of_le_one' (by norm_num) (by dsimp [k]; omega)

/-- Sum over all histories through a fixed location when prescribed leaves have a
joint probability bound. No independence between competing histories is required. -/
theorem law_largeHull_le {marked : Finset ℕ → Set Disorder} {q : ℝ≥0∞} {κ : ℝ}
    (hmarks : ∀ S, law (marked S) ≤ q^S.card) (hq : q ≤ ENNReal.ofReal (1/64))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (i s : ℕ) :
    law (largeHull marked κ i s) ≤ (2 : ℝ≥0∞)⁻¹ ^ ⌈(s : ℝ)^collarExponent κ⌉₊ := by
  apply law_hull_of_cost hmarks hq hκ1 i
  rintro ω ⟨t,o,ht,ho,hi,hs,hw⟩
  exact ⟨t,o,ht,by omega,by omega,Nat.ceil_le.mpr ((Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hs)
    (collarExponent_pos hκ).le).trans ((geometry t ht).cost_bound hκ)),hw⟩

/-- Padding costs at most three translations per unpadded placement and the
padded span is at most three times the charged tree span. -/
theorem law_collaredHull_le {marked : Finset ℕ → Set Disorder} {q : ℝ≥0∞} {κ : ℝ}
    (hmarks : ∀ S, law (marked S) ≤ q^S.card) (hq : q ≤ ENNReal.ofReal (1/64))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (i s : ℕ) :
    law (collaredHull marked κ i s) ≤ (2 : ℝ≥0∞)⁻¹ ^ ⌈((s : ℝ)/3)^collarExponent κ⌉₊ := by
  apply law_hull_of_cost hmarks hq hκ1 i
  rintro ω ⟨t,o,ht,ho,hi,hs,hw⟩
  have pad : hullPadding κ (span t) ≤ span t := by
    simpa only [hullPadding,Nat.floor_natCast] using
      (Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg (span t) : (0:ℝ) ≤ _) hκ1))
  have cap : (s : ℝ)/3 ≤ span t := by
    have hn : s ≤ 3*span t := by omega
    exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show s ≤ span t*3 by omega))
  exact ⟨t,o,ht,by omega,by omega,Nat.ceil_le.mpr ((Real.rpow_le_rpow (by positivity) cap
    (collarExponent_pos hκ).le).trans ((geometry t ht).cost_bound hκ)),hw⟩

/-- Stretched-exponential bound for trees of first-order physical bond resonances. -/
theorem law_largeResonantHull_le {κ ε : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ε ≤ 1/320) (Δ : ℝ) (i s : ℕ) :
    law (largeHull (resonantBonds Δ ε) κ i s) ≤ (2 : ℝ≥0∞)⁻¹ ^ ⌈(s : ℝ)^collarExponent κ⌉₊ :=
  law_largeHull_le (law_resonantBonds_le Δ ε) (ENNReal.ofReal_le_ofReal (by linarith)) hκ hκ1 i s

end BoundedMBL.BondHistory
