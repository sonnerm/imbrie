import imbrie.QR3PPly
import imbrie.QPBXTerms
import imbrie.QPBXEncG

/-! Every position listed in `ply_conjPos` points to a rotation node. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset QPBXT QPBXEncG QR3P

namespace QAEncoder
variable {L : ℕ}

theorem at_rotation {root : LEx L} : ∀ (a : LEx L) (pos p : List ℕ),
    atP root pos = some a → p ∈ ply_conjPos a pos →
    ∃ V S z z' b, atP root p = some (.un (.conj V) S z z' b)
  | .opq _, _, _, _, hp => by simp [ply_conjPos] at hp
  | .un k S z z' a, pos, p, ht, hp => by
    rcases mem_union.mp hp with h | h
    · cases k <;> simp at h
      subst p
      exact ⟨_, _, _, _, _, ht⟩
    · exact at_rotation a _ p (by rw [atP_append pos _ _ [0] ht]; simp [atP]) h
  | .word _ _ _ _ a _ _ _ _ as, pos, p, ht, hp => by
    rcases mem_union.mp hp with h | h
    · exact at_rotation a _ p (by rw [atP_append pos _ _ [0] ht]; simp [atP]) h
    · obtain ⟨k, _, hk⟩ := mem_biUnion.mp h
      exact at_rotation (as k) _ p (by rw [atP_append pos _ _ [k.val+1] ht]; simp [atP]) hk

end QAEncoder
