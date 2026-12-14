import imbrie.PXWeak

/-! # ST · grade lower bound for selected records

`sel_grade_ge`: every record selected by `Weak.sel P X` has grade `≥ P.a X.k`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.ST

theorem sel_grade_ge (P : Params) {L : ℕ} (X : State L) (i : X.ord.idx) (hi : i ∈ Weak.sel P X) :
    P.a X.k ≤ (X.ord.entry i).grade := by
  unfold Weak.sel at hi
  split at hi
  · rename_i h
    exact ((Set.Finite.mem_toFinset h).1 hi).1
  · exact absurd hi (Finset.notMem_empty _)

end PX.ST
