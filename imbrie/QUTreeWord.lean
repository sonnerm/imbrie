import imbrie.QUBxTree

/-! # QUTreeWord · booking and site-set inclusion lemmas for provenance trees

Round QA against upstream (2026-12-07), task TREE.

Retained booking and site-set monotonicity lemmas used by downstream provenance-tree invariants:
* `sub_foldr_union`, `book_sub_tBook`, `conn_sub_tBook`, `book_sub_base`: shell and base booking
  inclusions;
* `shell_sub_ext`: shell sites lie inside word-extension sites;
* `sitesN_rebook`: rebooking does not lose sites (`Partition.phys_subset_rebook`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open PX PX.PW QUBxTree

namespace QUTreeWord

/-- A member of a list of finsets lies in their union (`foldr`). -/
theorem sub_foldr_union {α : Type*} [DecidableEq α] :
    ∀ (l : List (Finset α)), ∀ s ∈ l, s ⊆ l.foldr (· ∪ ·) ∅
  | [], s, hs => by simp at hs
  | x :: xs, s, hs => by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact Finset.subset_union_left
    · exact (sub_foldr_union xs s hs).trans Finset.subset_union_right

variable {L : ℕ}

/-- The principal's booking lies in the shell's booking `Σ_t`. -/
theorem book_sub_tBook (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx) :
    (X.ord.entry i).book ⊆ Weak.tBook X i t :=
  Finset.subset_union_left

/-- A connector's booking lies in the shell's booking `Σ_t`. -/
theorem conn_sub_tBook (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx) {j : X.aIdx}
    (hj : j ∈ t.conns) : (X.atom j).book ⊆ Weak.tBook X i t := by
  unfold Weak.tBook
  exact (sub_foldr_union (t.conns.map fun j => (X.atom j).book) _
    (List.mem_map_of_mem (f := fun j => (X.atom j).book) hj)).trans Finset.subset_union_right

/-- The booking lies in the base `B_g` (two layers). -/
theorem book_sub_base (X : State L) (i : X.ord.idx) : (X.ord.entry i).book ⊆ Weak.base X i :=
  Finset.subset_union_left.trans Finset.subset_union_left

/-! ## The pass -/

section Pass
variable (P : Params) {Y : GState L}

theorem shell_sub_ext {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) (B : Finset (Fin Y.st.part.n))
    (k : Fin m) :
    sitesN Y.st (Weak.tBook Y.st (w k).1.1 (w k).1.2) ⊆
      sitesN Y.st (B ∪ Finset.univ.biUnion fun i => Weak.tBook Y.st (w i).1.1 (w i).1.2) :=
  Finset.image_subset_image (Y.st.part.phys_mono (Finset.Subset.trans (Finset.subset_biUnion_of_mem
    (fun i => Weak.tBook Y.st (w i).1.1 (w i).1.2) (Finset.mem_univ k)) Finset.subset_union_right))

end Pass

/-! ## The step -/

/-- **Rebooking does not lose sites** (for any new partition). -/
theorem sitesN_rebook {Z : GState L} (g : GData Z) (B : Finset (Fin Z.st.part.n)) :
    sitesN Z.st B ⊆ sitesN g.out.st (Z.st.part.rebook g.part B) :=
  Finset.image_subset_image (Partition.phys_subset_rebook Z.st.part g.part B)

end QUTreeWord
