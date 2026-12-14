import imbrie.PXCells

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX

variable {L : ℕ} {X : Partition L} {G U V : Finset (Fin L)}

theorem meet_collapsed (hc : ∀ x ∈ G, G ⊆ X.cell (X.cellOf x))
    (hu : (U ∩ G).Nonempty) (hv : (V ∩ G).Nonempty) :
    (X.meeting U ∩ X.meeting V).Nonempty := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  obtain ⟨hu,hug⟩ := Finset.mem_inter.mp hu
  obtain ⟨hv,hvg⟩ := Finset.mem_inter.mp hv
  refine ⟨X.cellOf u,Finset.mem_inter.mpr ⟨?_,?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,
      Finset.mem_inter.mpr ⟨hc u hug hug,hu⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,
    Finset.mem_inter.mpr ⟨hc u hug hvg,hv⟩⟩

end QATests
