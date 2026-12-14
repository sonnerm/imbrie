import imbrie.QR3PCells

/-! Local interval support stays within any superset of the tracked
support. -/

set_option autoImplicit false
noncomputable section
open Finset

namespace QAEncoder.Digits
variable {L : ℕ} {U : Finset ℤ}

theorem loc_sub : ∀ (a : QPBXT.LEx L), QPBXEncF.usubF a ⊆ U → QR3P.loc U a ⊆ U
  | .opq _, _ => inter_subset_left
  | .un _ _ _ _ a, h => by
    rw [QPBXEncF.usubF, union_subset_iff] at h
    exact union_subset h.1 (loc_sub a h.2)
  | .word _ _ _ _ a _ _ _ _ as, h => by
    simp only [QPBXEncF.usubF, union_subset_iff, Finset.biUnion_subset] at h
    refine union_subset (union_subset h.1.1 (loc_sub a h.1.2)) ?_
    exact biUnion_subset.mpr (fun i hi => union_subset (h.2 i hi).1 (loc_sub (as i) (h.2 i hi).2))

end QAEncoder.Digits
