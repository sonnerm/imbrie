import imbrie.ext.bounded_mbl.ResonantHull

/-! A simultaneous, integrable bound for the stretched-exponential weights of
all padded resonant hulls through a site. -/

noncomputable section
open MeasureTheory BoundedMBL BoundedMBL.BondHistory
open scoped ENNReal NNReal

namespace BoundedRG.HullMoment

def grade (κ : ℝ) (s : ℕ) : ℕ := ⌈((s:ℝ)/3)^collarExponent κ⌉₊

private def level (marked : Finset ℕ → Set Disorder) (κ : ℝ) (i k : ℕ) : Set Disorder :=
  {ω | ∃ s, k ≤ grade κ s ∧ ω ∈ collaredHull marked κ i s}

private theorem level_law {marked : Finset ℕ → Set Disorder} {q : ℝ≥0∞} {κ : ℝ}
    (hm : ∀ S, law (marked S) ≤ q^S.card) (hq : q ≤ ENNReal.ofReal (1/64))
    (hκ : 0≤κ) (h1 : κ≤1) (i k : ℕ) :
    law (level marked κ i k) ≤ (2:ℝ≥0∞)⁻¹^k := by
  classical
  by_cases ex : ∃ s, k ≤ grade κ s
  · let s := Nat.find ex
    have hs : k ≤ grade κ s := Nat.find_spec ex
    have inc : level marked κ i k ⊆ collaredHull marked κ i s := by
      rintro ω ⟨r,hr,t,o,fit,lo,hi,sz,hit⟩
      exact ⟨t,o,fit,lo,hi,(Nat.find_min' ex hr).trans sz,hit⟩
    exact (measure_mono inc).trans ((law_collaredHull_le hm hq hκ h1 i s).trans
      (pow_le_pow_right_of_le_one' (by norm_num) hs))
  · have empty : level marked κ i k = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun _ ⟨s,hs,_⟩ => ex ⟨s,hs⟩)
    simp [empty]

/-- A single measurable weight dominates every realized padded span through the
same site, even if the supplied marked events are only outer-measure bounded. -/
theorem hull_moment {marked : Finset ℕ → Set Disorder} {q : ℝ≥0∞} {κ : ℝ}
    (hm : ∀ S, law (marked S) ≤ q^S.card) (hq : q ≤ ENNReal.ofReal (1/64))
    (hκ : 0≤κ) (h1 : κ≤1) (i : ℕ) :
    ∃ W : Disorder → ℝ≥0∞, Measurable W ∧ (∫⁻ ω, W ω ∂law) ≤ 4 ∧
      ∀ ω s, ω ∈ collaredHull marked κ i s → (3/2:ℝ≥0∞)^grade κ s ≤ W ω := by
  classical
  let E (k : ℕ) := toMeasurable law (level marked κ i k)
  let f (k : ℕ) := (E k).indicator (fun _ => (3/2:ℝ≥0∞)^k)
  have meas k : Measurable (f k) := measurable_const.indicator (measurableSet_toMeasurable ..)
  refine ⟨fun ω => ∑' k, f k ω, Measurable.tsum meas, ?_, ?_⟩
  · rw [lintegral_tsum (fun k => (meas k).aemeasurable)]
    calc
      _ ≤ ∑' k : ℕ, ((3/2:ℝ≥0∞)*2⁻¹)^k := by
        apply ENNReal.tsum_le_tsum
        intro k
        rw [mul_pow]
        dsimp only [f,E]
        rw [lintegral_indicator_const (measurableSet_toMeasurable ..),measure_toMeasurable]
        exact mul_le_mul_right (level_law hm hq hκ h1 i k) _
      _ = 4 := by
        rw [ENNReal.tsum_geometric]
        have half : (3/2:ℝ≥0∞) = ↑(3/2:ℝ≥0) := by
          rw [ENNReal.coe_div (by norm_num : (2:ℝ≥0)≠0)]
          norm_num
        rw [half]
        change (1 - (↑(3/2:ℝ≥0) : ℝ≥0∞) * (↑(2:ℝ≥0) : ℝ≥0∞)⁻¹)⁻¹ = 4
        have diff : (1-(3/2)*2⁻¹:ℝ≥0)=1/4 := by
          apply tsub_eq_of_eq_add_rev
          norm_num
        rw [← ENNReal.coe_inv (by norm_num : (2:ℝ≥0)≠0), ← ENNReal.coe_mul,
          ← ENNReal.coe_one, ← ENNReal.coe_sub, diff, ← ENNReal.coe_inv (by norm_num)]
        norm_num
  · intro ω s hit
    have mem : ω ∈ E (grade κ s) := subset_toMeasurable law _ ⟨s,le_rfl,hit⟩
    exact (show (3/2:ℝ≥0∞)^grade κ s = f (grade κ s) ω from
      (Set.indicator_of_mem mem (fun _ => (3/2:ℝ≥0∞)^grade κ s)).symm).le.trans (ENNReal.le_tsum (f := fun k => f k ω) (grade κ s))

/-- The physical first-order bond resonances satisfy the joint leaf bound. -/
theorem first_order_hull_moment {κ ε : ℝ} (hκ : 0≤κ) (h1 : κ≤1)
    (hε : ε≤1/320) (Δ : ℝ) (i : ℕ) :
    ∃ W : Disorder → ℝ≥0∞, Measurable W ∧ (∫⁻ ω, W ω ∂law) ≤ 4 ∧
      ∀ ω s, ω ∈ collaredHull (resonantBonds Δ ε) κ i s →
        (3/2:ℝ≥0∞)^grade κ s ≤ W ω :=
  hull_moment (law_resonantBonds_le Δ ε) (ENNReal.ofReal_le_ofReal (by linarith)) hκ h1 i

end BoundedRG.HullMoment
