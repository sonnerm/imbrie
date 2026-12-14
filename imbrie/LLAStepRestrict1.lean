import imbrie.LLAStepStatements

/-! # Tasks 1-3 of the locality review: restriction commutes with brackets, the root expansion

`bracketRestrict`, `nestedRestrict`, `pairExpansionRoot` prove `BracketRestrict`,
`NestedRestrict`, `PairExpansionRoot` of `imbrie/LLAStepStatements.lean` exactly as stated. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ImbrieModel.LLAStep

open BoundedMBL (Interaction)
open ImbrieModel.IntervalAverage (restrictTo restrictTo_term_of_subset)

theorem bracketRestrict' : BracketRestrict := by
  intro L ι κ A B Y
  unfold restrictTo Interaction.bracket
  congr 1
  funext p
  obtain ⟨x, y⟩ := p
  simp only [Finset.union_subset_iff]
  by_cases hx : A.region x ⊆ Y <;> by_cases hy : B.region y ⊆ Y <;> simp [hx, hy]

theorem nestedRestrict' : NestedRestrict := by
  intro L ι κ A B Y n
  induction n with
  | zero => rfl
  | succ n ih =>
    change (restrictTo A Y).bracket (Interaction.nested (restrictTo A Y) (restrictTo B Y) n)
      = restrictTo (A.bracket (Interaction.nested A B n)) Y
    rw [ih]
    exact bracketRestrict' L _ _ A _ Y

theorem pairExpansionRoot' : PairExpansionRoot := by
  intro L Y I O μ hI hIY hO
  let B : Interaction L (Finset (Fin L)) := {
    region := fun _ => I
    term := fun S => if S = ∅ then O else 0
    supported := fun S => by
      split_ifs <;> first | exact hO | exact fun _ _ _ => Commute.zero_right _ }
  have tot : B.total = O := by
    unfold Interaction.total
    rw [Finset.sum_eq_single ∅]
    · simp [B]
    · intro S _ ne; simp [B, ne]
    · simp
  refine ⟨B, tot, ?_, ?_, ?_, ?_⟩
  · unfold Interaction.total
    have : ∀ S, (restrictTo B Y).term S = B.term S := fun S =>
      restrictTo_term_of_subset B (x := S) hIY
    simp only [this]
    exact tot
  · intro S _ j hj k hk z hz
    exact hI j hj k hk hz
  · intro i hi S _
    exact hi
  · unfold Interaction.totalMass
    rw [Finset.sum_eq_single ∅]
    · simp [B, Interaction.weight]
    · intro S _ ne; simp [B, Interaction.weight, ne]
    · simp

end ImbrieModel.LLAStep
