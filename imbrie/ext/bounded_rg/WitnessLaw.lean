import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.ENNReal.Inv

/-! A probability bound for local witnesses chosen from a finite radius menu. -/

open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace BoundedRG.WitnessLaw

variable {Ω ι ρ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype ρ]

/-- Sum over all admissible selections. A site may be omitted or supply one
witness. The probability input is needed only for each deterministic admissible
selection, while the covering selection may depend on the sample. -/
theorem packing_bound (μ : Measure Ω) (A : Set Ω) (E : (ι → Option ρ) → Set Ω)
    (ok : (ι → Option ρ) → Prop) (length : ρ → ℕ) (p : ρ → ℝ≥0∞)
    (θ : ℝ≥0∞) (hθ0 : θ≠0) (hθ1 : θ≤1)
    (cover : ∀ ω∈A, ∃ f, ok f ∧ ω∈E f)
    (size : ∀ f, ok f → Fintype.card ι ≤ ∑ i, (f i).elim 0 length)
    (mass : ∀ f, ok f → μ (E f) ≤ ∏ i, (f i).elim 1 p) :
    μ A ≤ (θ*(1+∑ r, p r/θ^(length r)))^(Fintype.card ι) := by
  classical
  let w (r : ρ) := p r/θ^(length r)
  let W (a : Option ρ) := a.elim 1 w
  let F (f : ι → Option ρ) := if ok f then E f else ∅
  have incl : A ⊆ ⋃ f, F f := by
    intro ω hω
    obtain ⟨f,hf,hit⟩ := cover ω hω
    exact Set.mem_iUnion.mpr ⟨f,by simpa [F,hf] using hit⟩
  have hθt : θ≠⊤ := (lt_of_le_of_lt hθ1 (by simp)).ne
  have split (a : Option ρ) : a.elim 1 p=θ^(a.elim 0 length)*W a := by
    cases a with
    | none => simp [W]
    | some r =>
      change p r=θ^(length r)*(p r/θ^(length r))
      rw [mul_comm,ENNReal.div_mul_cancel (pow_ne_zero _ hθ0) (ENNReal.pow_ne_top hθt)]
  have each (f : ι → Option ρ) : μ (F f)≤θ^(Fintype.card ι)*∏ i,W (f i) := by
    by_cases hf : ok f
    · apply (show μ (F f)≤∏ i,(f i).elim 1 p by simpa [F,hf] using mass f hf).trans
      simp_rw [split]
      rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
      exact mul_le_mul_left (pow_le_pow_right_of_le_one' hθ1 (size f hf)) _
    · simp [F,hf]
  calc
    μ A ≤ ∑ f, μ (F f) := (measure_mono incl).trans (measure_iUnion_fintype_le μ F)
    _ ≤ ∑ f : ι → Option ρ, θ^(Fintype.card ι)*∏ i,W (f i) := sum_le_sum (fun f _ => each f)
    _ = _ := by
      rw [←Finset.mul_sum,←Fintype.prod_sum (fun (_ : ι) (a : Option ρ) => W a),
        Fintype.sum_option]
      simp [W,w,mul_pow]

end BoundedRG.WitnessLaw
