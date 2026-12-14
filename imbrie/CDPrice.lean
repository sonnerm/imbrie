import imbrie.CDOwners
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-! # The price of one witness (paper E, first paragraph)

For a measure under which events of keys with pairwise disjoint boxes satisfy the product
bound, and each key costs at most `e^{-λ a}`, the intersection of the events of a set of
owners that is two-coloured with disjoint boxes inside each colour costs at most
`e^{-λ N / 2}`, `N` the sum of the owner scales. -/

noncomputable section
namespace ImbrieModel.CD
open Finset MeasureTheory Real

theorem witness_price {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Ev : Key → Set Ω)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (indep : ∀ S : Finset Key, (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Disjoint (box e) (box e')) →
      μ (⋂ e ∈ S, Ev e) ≤ ∏ e ∈ S, μ (Ev e))
    (price : ∀ e, μ (Ev e) ≤ ENNReal.ofReal (exp (-lam * scale e)))
    (O : Finset Key) (col : Key → Bool)
    (hcol : ∀ e ∈ O, ∀ e' ∈ O, e ≠ e' → col e = col e' → Disjoint (box e) (box e')) :
    μ (⋂ e ∈ O, Ev e) ≤ ENNReal.ofReal (exp (-(lam / 2) * ∑ e ∈ O, (scale e : ℝ))) := by
  classical
  let red := O.filter (fun e => col e = true)
  let blue := O.filter (fun e => ¬ col e = true)
  have bound : ∀ S, S = red ∨ S = blue →
      μ (⋂ e ∈ O, Ev e) ≤ ENNReal.ofReal (exp (-lam * ∑ e ∈ S, (scale e : ℝ))) := by
    intro S hS
    have sub : S ⊆ O := by rcases hS with rfl | rfl <;> exact filter_subset _ _
    have sep : ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Disjoint (box e) (box e') := by
      intro e he e' he' hne
      refine hcol e (sub he) e' (sub he') hne ?_
      rcases hS with rfl | rfl
      · exact (mem_filter.mp he).2.trans (mem_filter.mp he').2.symm
      · exact (Bool.eq_false_of_not_eq_true (mem_filter.mp he).2).trans
          (Bool.eq_false_of_not_eq_true (mem_filter.mp he').2).symm
    calc μ (⋂ e ∈ O, Ev e) ≤ μ (⋂ e ∈ S, Ev e) := by
          apply measure_mono
          intro ω hω
          simp only [Set.mem_iInter] at hω ⊢
          exact fun e he => hω e (sub he)
      _ ≤ ∏ e ∈ S, μ (Ev e) := indep S sep
      _ ≤ ∏ e ∈ S, ENNReal.ofReal (exp (-lam * scale e)) := prod_le_prod (fun e _ => price e)
      _ = ENNReal.ofReal (exp (-lam * ∑ e ∈ S, (scale e : ℝ))) := by
          rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le), ← exp_sum, mul_sum]
  have split : (∑ e ∈ red, (scale e : ℝ)) + ∑ e ∈ blue, (scale e : ℝ) = ∑ e ∈ O, (scale e : ℝ) := by
    rw [← sum_union (disjoint_filter_filter_not _ _ _), filter_union_filter_not_eq]
  by_cases h : (∑ e ∈ red, (scale e : ℝ)) ≤ ∑ e ∈ blue, (scale e : ℝ)
  · refine (bound blue (Or.inr rfl)).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
    nlinarith
  · refine (bound red (Or.inl rfl)).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
    nlinarith

end ImbrieModel.CD
