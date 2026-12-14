import imbrie.QATestsArmBalance
import imbrie.QATestsEarlier

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace QATests

open PX

variable {L : ℕ}

variable {R : Finset (Fin L) → ℕ → Prop} {E D G B : Finset (Fin L)}
    {f g : Finset (Fin L) → ℕ} {b p M : ℕ} {U : Fin M → Finset (Fin L)}
    {c : Fin M → ℕ}

theorem balance_chain
    (h : ArmBalance R E D G f g b B p)
    (hb : PV.IsIval B) (hu : ∀ i, PV.IsIval (U i))
    (hr : ∀ i, (U i ∩ (B ∪ shellEarlier U i)).Nonempty)
    (hstep : ∀ i A d, B ⊆ A → PV.IsIval A → (U i ∩ A).Nonempty →
      ArmBalance R E D G f g b A d → ArmBalance R E D G f g b (U i ∪ A) (c i + d)) :
    ArmBalance R E D G f g b (B ∪ Finset.univ.biUnion U) (p + ∑ i, c i) := by
  let J := fun n : ℕ => Finset.univ.filter fun i : Fin M => i.val < n
  have hrec (n : ℕ) (hn : n ≤ M) :
      ArmBalance R E D G f g b (B ∪ (J n).biUnion U) (p + ∑ i ∈ J n, c i) := by
    induction n with
    | zero => simpa [J] using h
    | succ n ih =>
      let i : Fin M := ⟨n,hn⟩
      have he : J (n+1) = insert i (J n) := by
        ext k
        simp only [J,Finset.mem_filter,Finset.mem_insert,Finset.mem_univ,true_and]
        have hi : i.val = n := rfl
        omega
      have hi : i ∉ J n := by
        intro hh
        exact lt_irrefl n (Finset.mem_filter.mp hh).2
      rw [he,Finset.sum_insert hi,Finset.biUnion_insert,Finset.union_left_comm,Nat.add_left_comm]
      exact hstep i _ _ Finset.subset_union_left (retained_prefix hb hu hr n)
        (hr i) (ih (by omega))
  have hj : J M = Finset.univ := Finset.filter_true_of_mem (fun i _ => i.isLt)
  simpa only [hj] using hrec M le_rfl

end QATests
