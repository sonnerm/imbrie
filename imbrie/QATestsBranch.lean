import imbrie.PXCells

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace QATests

open PX

variable {L : ℕ}
variable {M n : ℕ}

def shellEarlier (U : Fin M → Finset (Fin n)) (i : Fin M) :=
  (Finset.univ.filter fun j : Fin M => j < i).biUnion U

def branchIx (J : Finset (Fin M)) (i : Fin J.card) :=
  ((J.orderIsoOfFin rfl) i).val

theorem branch_mem (J : Finset (Fin M)) (i : Fin J.card) : branchIx J i ∈ J :=
  ((J.orderIsoOfFin rfl) i).property

theorem branch_sum (J : Finset (Fin M)) (c : Fin M → ℕ) :
    (∑ i, c (branchIx J i)) = ∑ j ∈ J, c j := by
  rw [← Finset.sum_attach J c]
  exact Fintype.sum_equiv (J.orderIsoOfFin rfl).toEquiv _ _ (fun _ => rfl)

theorem branch_meeting (Y : Partition L) {A G T : Finset (Fin L)}
    (ht : T ⊆ A) (ha : A ⊆ T ∪ G) (hne : (T ∩ G).Nonempty)
    (hco : ∀ x ∈ G, G ⊆ Y.cell (Y.cellOf x)) :
    Y.meeting T = Y.meeting A := by
  apply Finset.ext
  intro c
  constructor
  · intro hc
    obtain ⟨-,x,hx⟩ := Finset.mem_filter.mp hc
    obtain ⟨hxc,hxt⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,Finset.mem_inter.mpr ⟨hxc,ht hxt⟩⟩
  intro hc
  obtain ⟨-,x,hx⟩ := Finset.mem_filter.mp hc
  obtain ⟨hxc,hxa⟩ := Finset.mem_inter.mp hx
  rcases Finset.mem_union.mp (ha hxa) with h | h
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,Finset.mem_inter.mpr ⟨hxc,h⟩⟩
  obtain ⟨z,hz⟩ := hne
  obtain ⟨hzt,hzg⟩ := Finset.mem_inter.mp hz
  have hi := hco _ h hzg
  rw [Y.cellOf_eq hxc] at hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,Finset.mem_inter.mpr ⟨hi,hzt⟩⟩

end QATests
