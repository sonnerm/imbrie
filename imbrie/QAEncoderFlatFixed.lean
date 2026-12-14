import imbrie.QAEncoderFlatWitness
import imbrie.QAEncoderOpaque
import imbrie.QAEncoderCarrier
import imbrie.QAEncoderFixed

/-! # Comparing connector prices after packing

An ordinary colleague is a shell. A connector is opaque or a note.
Neither shares a header with a rotation. Its charged set is unchanged
if the connector contains a slot, and empty otherwise. The price of
the packed leaves is bounded independently by their total hull.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace QAEncoder.Flat
open Trace
variable {L : ℕ} {g g' : QPBXEncF.Gd} {U : Finset ℤ} {p : List ℕ} {C : QPCodex.CellRule.Cells L}

private theorem propagate {A B : Finset ℤ} (h : A ⊆ B) (ha : A ≠ ∅) : B ≠ ∅ :=
  (nonempty_iff_ne_empty.mpr ha |>.mono h).ne_empty

private theorem drops_none {a : QPBXTC.CLEx L} (h : Thread.Colleague a ∨ Thread.Connector a) :
    QPCodex.CellRule.dropped (C p) U a.toL = ∅ := by
  cases a with
  | opq | shell => rfl
  | word => exact False.elim (h.elim id id)
  | un k =>
    cases k with
    | note => rfl
    | _ => exact False.elim (h.elim id id)

private theorem same_price {a : QPBXTC.CLEx L} {S : Finset (Fin L)}
    (hs : S = ∅) (h : Thread.Colleague a ∨ Thread.Connector a)
    (hj : QPBXEncF.usubF a.toL ≠ ∅ → g.chI p = g'.chI p) :
    paidJump C U g' p S (slim a).toL = paidJump C U g p S a.toL := by
  rw [paidJump,paidJump,drops_none (h.imp colleague connector),drops_none h,tracked,hs,
    QPBXBitsGeo.img_empty,empty_union]
  by_cases ht : QPBXEncF.usubF a.toL = ∅
  · rw [ht,inter_empty,inter_empty]
  · rw [hj ht]

private theorem leaf (e : QPBXTC.CEx L) (p : List ℕ) (n : ℕ) :
    fixedWindow C U g (QPBXTC.CLEx.opq e).toL p ≤ n + Opaque.total (.opq e) := by
  refine le_trans ?_ (Nat.le_add_left _ _)
  rw [QPBXTC.CLEx.toL,fixedWindow,Opaque.total,Opaque.hull,← QPBXEncF.winF_portOf 0]
  exact QPBXFlow.winF_portOf_le 0 (inter_subset_right.trans inter_subset_right)

theorem fixed (C : QPCodex.CellRule.Cells L) (U : Finset ℤ) (g g' : QPBXEncF.Gd) :
    ∀ (a : QPBXTC.CLEx L) (p : List ℕ), Thread.Slots a →
      (QPBXEncF.usubF a.toL ≠ ∅ → Copies a (focus g p) (focus g' p)) →
      fixedWindow C U g' (slim a).toL p ≤
        fixedWindow C U g a.toL p + Opaque.total (slim a)
  | .opq e, p, _, _ => leaf e p _
  | .un k S z z' a, p, hs, hc => by
    rcases cases_node k S z z' a with h | ⟨_,_,_,h⟩
    · rw [h,QPBXTC.CLEx.toL,QPBXTC.CLEx.toL,fixedWindow,fixedWindow,Opaque.total]
      refine fixed C U g g' a _ hs.2 fun ht => ?_
      have h₀ := hc (propagate subset_union_right ht) ht
      rw [focus_child,focus_child] at h₀
      exact h₀
    · rw [h]; exact leaf _ p _
  | .word cc S₀ z₀ z₀' a m S z z' as, p, hs, hc => by
    rw [slim,QPBXTC.CLEx.toL,QPBXTC.CLEx.toL,fixedWindow,fixedWindow,Opaque.total,add_add_add_comm,← sum_add_distrib]
    refine Nat.add_le_add (fixed C U g g' a _ hs.2.1 ?_) ?_
    · intro ht
      have h₀ := (hc (propagate (subset_union_right.trans subset_union_left) ht)).1
      rw [focus_child,focus_child] at h₀
      exact h₀
    · refine sum_le_sum fun i _ => ?_
      have hi := subset_biUnion_of_mem (fun j => QPBXT.img (S j) ∪ QPBXEncF.usubF (as j).toL) (mem_univ i)
      have hk := fun ht => (hc (propagate (subset_union_right.trans (hi.trans subset_union_right)) ht)).2 i
      rw [same_price (g := g) (g' := g') (p := p ++ [i.val+1]) (hs.2.2 i).1 (Or.inl (hs.2.2 i).2.1) (fun ht => (hk ht).1 ht),
        add_right_comm (fixedWindow C U g _ _)]
      refine Nat.add_le_add_right (fixed C U g g' (as i) _ (hs.2.2 i).2.2 ?_) _
      intro ht
      have h₁ := (hk ht).2
      rw [focus_child,focus_child] at h₁
      exact h₁
  | .shell σ cc κ S₀ z₀ z₀' a m nums S z z' as, p, hs, hc => by
    rw [slim,QPBXTC.CLEx.toL,QPBXTC.CLEx.toL,fixedWindow,fixedWindow,fixedWindow,fixedWindow,Opaque.total,
      add_add_add_comm,← sum_add_distrib]
    refine Nat.add_le_add (fixed C U g g' a _ hs.2.1 ?_) ?_
    · intro ht
      have h₀ := (hc (propagate (subset_union_right.trans
        (subset_union_right.trans subset_union_left)) ht)).1
      rw [focus_child,focus_child,focus_child,focus_child] at h₀
      exact h₀
    · refine sum_le_sum fun i _ => ?_
      have hi := subset_biUnion_of_mem (fun j => QPBXT.img (S j) ∪ QPBXEncF.usubF (as j).toL) (mem_univ i)
      have hk := fun ht => (hc (propagate (subset_union_right.trans (hi.trans subset_union_right)) ht)).2 i
      rw [same_price (g := g) (g' := g') (p := p ++ [i.val+1]) (hs.2.2 i).1 (Or.inr (hs.2.2 i).2.1) (fun ht => (hk ht).1 ht),
        add_right_comm (fixedWindow C U g _ _)]
      refine Nat.add_le_add_right (fixed C U g g' (as i) _ (hs.2.2 i).2.2 ?_) _
      intro ht
      have h₁ := (hk ht).2
      rw [focus_child,focus_child] at h₁
      exact h₁

end QAEncoder.Flat
