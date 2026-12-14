import imbrie.QATestsArmBounds

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

variable {L : ℕ}


def lowZone (I S : Finset (Fin L)) : Finset (Fin L) :=
  Finset.univ.filter fun x => x ∉ S ∧ ∀ z ∈ I, x < z

def highZone (I S : Finset (Fin L)) : Finset (Fin L) :=
  Finset.univ.filter fun x => x ∉ S ∧ ∀ z ∈ I, z < x

def lowMark (I T : Finset (Fin L)) : Finset (Fin L) :=
  T.filter fun x => ∀ z ∈ I, x < z

def highMark (I T : Finset (Fin L)) : Finset (Fin L) :=
  T.filter fun x => ∀ z ∈ I, z < x

def markedCells (M U : Finset (Fin L)) : ℕ := (U ∩ M).card

variable {I T G U A : Finset (Fin L)}

theorem marked_union (M U A : Finset (Fin L)) :
    markedCells M (U ∪ A) ≤ markedCells M U + markedCells M A := by
  unfold markedCells
  rw [Finset.union_inter_distrib_right]
  exact Finset.card_union_le _ _

theorem marks_disjoint (hi : I.Nonempty) (T : Finset (Fin L)) :
    Disjoint (lowMark I T) (highMark I T) := by
  obtain ⟨z,hz⟩ := hi
  exact Finset.disjoint_left.mpr (fun x hx hy => lt_asymm ((Finset.mem_filter.mp hx).2 z hz)
    ((Finset.mem_filter.mp hy).2 z hz))

theorem marks_cost (hi : I.Nonempty) (T A : Finset (Fin L)) :
    markedCells (lowMark I T) A + markedCells (highMark I T) A ≤ (A \ I).card := by
  have hd : Disjoint (A ∩ lowMark I T) (A ∩ highMark I T) :=
    (marks_disjoint hi T).mono Finset.inter_subset_right Finset.inter_subset_right
  unfold markedCells
  rw [← Finset.card_union_of_disjoint hd]
  apply Finset.card_le_card
  intro x hx
  rcases Finset.mem_union.mp hx with h | h <;>
    obtain ⟨ha,hm⟩ := Finset.mem_inter.mp h <;>
    exact Finset.mem_sdiff.mpr ⟨ha,fun hi => lt_irrefl x ((Finset.mem_filter.mp hm).2 x hi)⟩

theorem zones_cover (hi : I.Nonempty) (hi' : I ⊆ G) (hg : PV.IsIval G) :
    U ⊆ lowZone I G ∪ highZone I G ∪ G := by
  intro x _
  by_cases hx : x ∈ G
  · exact Finset.mem_union_right _ hx
  refine Finset.mem_union_left _ ?_
  obtain ⟨z,hz⟩ := hi
  rcases le_total x z with h | h
  · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,?_⟩)
    intro y hy
    exact lt_of_not_ge (fun hh => hx (hg _ _ x (hi' hy) (hi' hz) hh h))
  refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,?_⟩)
  intro y hy
  exact lt_of_not_ge (fun hh => hx (hg _ _ x (hi' hz) (hi' hy) h hh))

theorem low_separated (hi : I.Nonempty) (hi' : I ⊆ G) (hg : PV.IsIval G) :
    BeyondGuard (lowZone I G) G := by
  left
  intro x hx y hy
  obtain ⟨z,hz⟩ := hi
  obtain ⟨-,hn,h⟩ := Finset.mem_filter.mp hx
  exact lt_of_not_ge (fun h' => hn (hg _ _ x hy (hi' hz) h' (h z hz).le))

theorem high_separated (hi : I.Nonempty) (hi' : I ⊆ G) (hg : PV.IsIval G) :
    BeyondGuard (highZone I G) G := by
  right
  intro x hx y hy
  obtain ⟨z,hz⟩ := hi
  obtain ⟨-,hn,h⟩ := Finset.mem_filter.mp hx
  exact lt_of_not_ge (fun h' => hn (hg _ _ x (hi' hz) hy (h z hz).le h'))

end QATests
