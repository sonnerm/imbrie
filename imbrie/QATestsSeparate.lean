import imbrie.PXCells

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX

variable {L : ℕ}

theorem meeting_same_cell (Y : Partition L) {T U : Finset (Fin L)} (ht : T.Nonempty)
    (htu : T ⊆ U) (hs : ∀ x ∈ U, U ⊆ Y.cell (Y.cellOf x)) :
    Y.meeting T = Y.meeting U := by
  apply Finset.ext
  intro c
  constructor
  · intro hc
    obtain ⟨-,x,hx⟩ := Finset.mem_filter.mp hc
    obtain ⟨hxc,hxt⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,Finset.mem_inter.mpr ⟨hxc,htu hxt⟩⟩
  intro hc
  obtain ⟨-,x,hx⟩ := Finset.mem_filter.mp hc
  obtain ⟨hxc,hxu⟩ := Finset.mem_inter.mp hx
  obtain ⟨y,hy⟩ := ht
  have he := hs x hxu
  rw [Y.cellOf_eq hxc] at he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,Finset.mem_inter.mpr ⟨he (htu hy),hy⟩⟩

end QATests
