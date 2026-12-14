import imbrie.QPBXEncF

/-! Reachability of the tracked support in a labeled expression. -/

set_option autoImplicit false
noncomputable section
open Finset QPBXEncF

namespace QAEncoder.Leaders
variable {L : ℕ}

theorem reach_subset {U : Finset ℤ} :
    ∀ a : QPBXT.LEx L, usubF a ⊆ U → reachF U a ⊆ U
  | .opq _, _ => inter_subset_left
  | .un k _ _ _ a, h => by
    rw [usubF,union_subset_iff] at h
    refine union_subset (union_subset h.1 (reach_subset a h.2)) ?_
    cases k <;> first | exact inter_subset_left | exact empty_subset _
  | .word _ _ _ _ a _ _ _ _ as, h => by
    simp only [usubF,union_subset_iff,Finset.biUnion_subset] at h
    exact union_subset (union_subset h.1.1 (reach_subset a h.1.2))
      (biUnion_subset.mpr fun i hi => union_subset (h.2 i hi).1 (reach_subset (as i) (h.2 i hi).2))

end QAEncoder.Leaders
