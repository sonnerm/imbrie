import imbrie.I1JPass

/-! # Accepted base shell for short records

Every short record of the completed pass has an accepted base shell.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX

variable {L : ℕ}

/-- Every short record of the completed pass has an accepted base shell. -/
theorem acc_base_of_short {P : PX.Params} {X : State L} {i : X.ord.idx}
    (hn : ¬ I1JPass.IsLongF P X i) : ShellIx.base ∈ Weak.acc P X i := by
  have hb : ShellIx.base ∈ Weak.shells X i := by
    simp only [Weak.shells, ShellIx.admissible, Finset.mem_union, Finset.mem_singleton, true_or]
  refine Finset.mem_filter.mpr ⟨hb, ?_⟩
  by_cases hc : Weak.Crowded P X i
  · by_contra h
    exact hn (Or.inr ⟨hc, fun h' => h (h' _ hb)⟩)
  · have hl : ¬ Weak.IsLongPhys P X i := fun h => hn (Or.inl h)
    simpa only [Weak.Accepted, Weak.tBook, Weak.tGrade, ShellIx.conns, List.map_nil,
      List.foldr_nil, List.sum_nil, Finset.union_empty, add_zero, Weak.reset_of_not_crowded P X hc]
      using (le_of_not_gt hl)

end QATests
