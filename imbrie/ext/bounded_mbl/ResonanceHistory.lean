import imbrie.ext.bounded_mbl.Resonance
import imbrie.ext.anderson.Resample

/-! # Joint probability of physical bond resonances in the bounded-disorder chain -/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace BoundedMBL

/-- Every bond in the specified set is resonant, including bonds sharing an endpoint. -/
def resonantBonds (Δ ε : ℝ) (s : Finset ℕ) : Set Disorder :=
  {ω | ∀ j ∈ s, BondResonant Δ ε ω j}

private theorem measurable_resonantBonds (Δ ε : ℝ) (s : Finset ℕ) :
    MeasurableSet (resonantBonds Δ ε s) := by
  unfold resonantBonds BondResonant
  simp only [Set.ofPred_forall, Set.ofPred_exists]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun k => measurableSet_lt
      ((((measurable_pi_apply j).sub (measurable_pi_apply (j + 1))).add measurable_const).abs)
      measurable_const

private theorem unif_resonant_endpoint (Δ ε x : ℝ) :
    WeakLink.unif {y | ∃ k : Fin 5, |x - y + Δ * ((k : ℕ) - 2 : ℝ)| < ε} ≤
      ENNReal.ofReal (5 * ε) := by
  rw [Set.ofPred_exists]
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ : Fin 5 => ENNReal.ofReal ε) fun k _ => ?_).trans_eq ?_)
  · refine (measure_mono ?_).trans (unif_abs_sub_lt_le (x + Δ * ((k : ℕ) - 2 : ℝ)) ε)
    intro y hy
    change |x - y + Δ * ((k : ℕ) - 2 : ℝ)| < ε at hy
    change |y - (x + Δ * ((k : ℕ) - 2 : ℝ))| < ε
    rwa [abs_sub_comm, add_sub_right_comm]
  · simp [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5)]

/-- The joint probability is at most `(5ε)^|s|`. Resampling the right endpoint
of the rightmost bond gives a uniform conditional bound even for adjacent bonds. -/
theorem law_resonantBonds_le (Δ ε : ℝ) (s : Finset ℕ) :
    law (resonantBonds Δ ε s) ≤ ENNReal.ofReal (5 * ε) ^ s.card := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp [resonantBonds]
  | insert i s hlt ih =>
    let q := ENNReal.ofReal (5 * ε)
    have hi : i ∉ s := fun h => (hlt i h).false
    rw [Finset.card_insert_of_notMem hi, pow_succ]
    let upd := fun p : Disorder × ℝ => Function.update p.1 (i+1) p.2
    have hmap : (law.prod WeakLink.unif).map upd = law :=
      Anderson.map_update_disorderLaw WeakLink.unif (i+1)
    have hs : MeasurableSet (resonantBonds Δ ε (insert i s)) := measurable_resonantBonds ..
    calc
      _ = ∫⁻ ω, WeakLink.unif {v | upd (ω,v) ∈ resonantBonds Δ ε (insert i s)} ∂law := by
        conv_lhs => rw [← hmap]
        rw [Measure.map_apply measurable_update' hs,
          Measure.prod_apply (measurable_update' hs)]
        rfl
      _ ≤ ∫⁻ ω, (resonantBonds Δ ε s).indicator (fun _ => q) ω ∂law := by
        apply lintegral_mono
        intro ω
        by_cases good : ω ∈ resonantBonds Δ ε s
        · rw [Set.indicator_of_mem good]
          refine (measure_mono ?_).trans (unif_resonant_endpoint Δ ε (ω i))
          intro v hv
          have h := hv i (Finset.mem_insert_self i s)
          simpa [upd, BondResonant, Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self i))] using h
        · rw [Set.indicator_of_notMem good]
          have he : {v | upd (ω,v) ∈ resonantBonds Δ ε (insert i s)} = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro v hv
            apply good
            intro j hj
            have h := hv j (Finset.mem_insert_of_mem hj)
            have hj₁ : j ≠ i+1 := by have := hlt j hj; omega
            have hj₂ : j+1 ≠ i+1 := by have := hlt j hj; omega
            simpa [upd, BondResonant, Function.update_of_ne hj₁, Function.update_of_ne hj₂] using h
          simp [he]
      _ = law (resonantBonds Δ ε s) * q := by
        rw [lintegral_indicator_const (measurable_resonantBonds ..), mul_comm]
      _ ≤ _ := mul_le_mul_left ih q

end BoundedMBL
