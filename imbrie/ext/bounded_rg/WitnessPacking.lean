import imbrie.ext.bounded_rg.HullMoment

/-! Disjoint selection of integer intervals witnessing simultaneous local marks. -/
open Finset
namespace BoundedRG.HullMoment

/-- Intervals at the given centers with the prescribed radii are disjoint.
The test uses their nominal endpoints, also at the boundary of a chain. -/
def separatedWitnesses (T : Finset ℕ) (r : ℕ → ℕ) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i≠j → i+r i+r j < j ∨ j+r i+r j < i

/-- Choosing a largest remaining radius and deleting nearby centers leaves
disjoint intervals. A selected radius r pays for at most 4r+1 centers. -/
theorem pack_witnesses (S : Finset ℕ) (r : ℕ → ℕ) :
    ∃ T⊆S, separatedWitnesses T r ∧ S.card≤∑ i ∈ T, (4*r i+1) := by
  classical
  refine Finset.strongInductionOn S ?_
  intro S ih
  rcases S.eq_empty_or_nonempty with empty|ne
  · subst S
    exact ⟨∅,Subset.rfl,by simp [separatedWitnesses],by simp⟩
  obtain ⟨c,hc,big⟩ := exists_max_image S r ne
  let D := S.filter fun j => c+2*r c < j ∨ j+2*r c < c
  have sub : D⊆S := filter_subset ..
  have out : c∉D := by simp [D]
  have strict : D⊂S := ⟨sub,fun back => out (back hc)⟩
  obtain ⟨T,hT,disj,paid⟩ := ih D strict
  have ct : c∉T := fun h => out (hT h)
  have far (j : ℕ) (hj : j∈T) : c+r c+r j < j ∨ j+r c+r j < c := by
    have far := (mem_filter.mp (hT hj)).2
    have cap := big j (sub (hT hj))
    omega
  refine ⟨insert c T,insert_subset hc (hT.trans sub),?_,?_⟩
  · intro i hi j hj ij
    by_cases ic : i=c
    · subst i
      exact far j ((mem_insert.mp hj).resolve_left ij.symm)
    have hi' := (mem_insert.mp hi).resolve_left ic
    by_cases jc : j=c
    · subst j
      rcases far i hi' with h|h
      · right; omega
      · left; omega
    · exact disj i hi' j ((mem_insert.mp hj).resolve_left jc) ij
  · let I := Icc (c-2*r c) (c+2*r c)
    have cover : S⊆D∪I := by
      intro i hi
      by_cases mem : i∈D
      · exact mem_union_left _ mem
      · apply mem_union_right
        have near : ¬(c+2*r c < i ∨ i+2*r c < c) := fun h => mem (mem_filter.mpr ⟨hi,h⟩)
        exact mem_Icc.mpr ⟨by omega,by omega⟩
    have length : I.card≤4*r c+1 := by
      dsimp [I]
      rw [Nat.card_Icc]
      omega
    rw [sum_insert ct]
    exact (card_le_card cover).trans ((card_union_le D I).trans (by omega))

end BoundedRG.HullMoment
