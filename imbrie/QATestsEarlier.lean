import imbrie.PXShellB
import imbrie.QATestsBranch

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX

variable {L M : ℕ} {B : Finset (Fin L)} {U : Fin M → Finset (Fin L)}

theorem retained_prefix (hb : PV.IsIval B) (hu : ∀ i, PV.IsIval (U i))
    (hr : ∀ i, (U i ∩ (B ∪ shellEarlier U i)).Nonempty) (n : ℕ) :
    PV.IsIval (B ∪ (Finset.univ.filter fun i : Fin M => i.val < n).biUnion U) := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    by_cases hn : n < M
    · let j : Fin M := ⟨n,hn⟩
      have he : (Finset.univ.filter fun i : Fin M => i.val < n+1) =
          insert j (Finset.univ.filter fun i : Fin M => i.val < n) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_univ,true_and]
        have hj : j.val = n := rfl
        omega
      rw [he,Finset.biUnion_insert,Finset.union_left_comm]
      exact ival_union (hu j) ih (hr j)
    have he : (Finset.univ.filter fun i : Fin M => i.val < n+1) =
        (Finset.univ.filter fun i : Fin M => i.val < n) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      omega
    rw [he]
    exact ih

end QATests
