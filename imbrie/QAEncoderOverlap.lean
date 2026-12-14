import imbrie.QAEncoderAddresses
import imbrie.QAEncoderCarrier
import imbrie.QAEncoderOpaque

/-! # Charging the fixed window against opaque leaves and jump hulls

Every fixed window along a valid program is bounded by the opaque total
plus twice the sum of the cardinalities of the jump hulls at all shell
connector addresses.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL

namespace QAEncoder.Launch
open Trace
variable {L : ℕ}

private theorem free {a : QPBXTC.CLEx L} {o : Bool} {u v : Config L} {g : QPBXEncF.Gd} {p : List ℕ}
    (hc : Thread.Colleague a) (h : Thread.Program a o ∅ (focus g p) u v)
    (cells : QPCodex.CellRule.Cells L)
    (U : Finset ℤ) (S : Finset (Fin L)) : paidJump cells U g p S a.toL = 0 := by
  have he := Thread.no_jump hc h (cells p) U S
  simp only [Thread.jump,focus,List.append_nil] at he
  rw [paidJump,he,QPBXEncFChk.hullLen_empty]

variable (root : QPBXT.LEx L) (cells : QPCodex.CellRule.Cells L) (g : QPBXEncF.Gd)

theorem charge : ∀ (a : QPBXTC.CLEx L) (p : List ℕ) (o : Bool) (J : Finset ℤ) (u v : Config L),
    Thread.Slots a → QPBXEncG.atP root p = some a.toL → Thread.Program a o J (focus g p) u v →
    fixedWindow cells (QPBXEncF.usubF root) g a.toL p ≤ Opaque.total a +
      2 * ∑ q ∈ addresses a p, (jumpHull root cells g q).card
  | .opq e, _, _, _, _, _, _, _, _ => by
    simp only [QPBXTC.CLEx.toL,fixedWindow,Opaque.total,Opaque.hull,addresses,sum_empty,mul_zero,
      add_zero,QREBGuide.hullLen_eq_card]
    apply card_le_card
    apply hull_mono
    exact inter_subset_right.trans inter_subset_right
  | .un _ _ _ _ a, p, _, _, _, _, hs, ht, h => by
    obtain ⟨u,v,_,_,h⟩ := h
    rw [focus_child] at h
    refine charge a (p ++ [0]) _ _ _ _ hs.2 ?_ h
    rw [QPBXEncG.atP_append _ _ _ _ ht,QPBXTC.CLEx.toL,QPBXEncG.atP,QPBXEncG.atP_nil]
  | .word cc S₀ z₀ z₀' a m S z z' as, p, _, _, _, _, hs, ht, h => by
    obtain ⟨_,_,_,_,h,hk⟩ := h
    rw [focus_child] at h
    have hu : QPBXEncG.atP root (p ++ [0]) = some a.toL := by
      rw [QPBXEncG.atP_append _ _ _ _ ht,QPBXTC.CLEx.toL,QPBXEncG.atP,QPBXEncG.atP_nil]
    have h₀ := charge a _ _ _ _ _ hs.2.1 hu h
    rw [QPBXTC.CLEx.toL,fixedWindow,word_sum,Opaque.total,Nat.mul_add,add_add_add_comm]
    refine Nat.add_le_add h₀ ?_
    rw [Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hi := hk i
    rw [focus_child] at hi
    rw [free (hs.2.2 i).2.1 hi, mul_zero,add_zero]
    refine charge (as i) _ _ _ _ _ (hs.2.2 i).2.2 ?_ hi
    simp only [QPBXEncG.atP_append _ _ _ _ ht,QPBXTC.CLEx.toL,QPBXEncG.atP,i.isLt,↓reduceDIte,
      QPBXEncG.atP_nil]
  | .shell σ cc κ S₀ z₀ z₀' a m nums S z z' as, p, _, _, _, _, hs, ht, h => by
    obtain ⟨_,_,h,hk⟩ := h
    rw [focus_child,focus_child,List.append_assoc] at h
    have hu : QPBXEncG.atP root (p ++ [0,0]) = some a.toL := by
      rw [QPBXEncG.atP_append _ _ _ _ ht,QPBXTC.CLEx.toL,QPBXEncG.atP,QPBXEncG.atP,
        QPBXEncG.atP_nil]
    have h₀ := charge a _ _ _ _ _ hs.2.1 hu h
    rw [QPBXTC.CLEx.toL,fixedWindow,fixedWindow,shell_sum,Opaque.total,Nat.mul_add,
      add_add_add_comm,List.append_assoc]
    refine Nat.add_le_add h₀ ?_
    rw [Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    obtain ⟨_,_,_,hi⟩ := hk i
    rw [focus_child] at hi
    have he : QPBXEncG.atP root (p ++ [i.val+1]) = some (as i).toL := by
      simp only [QPBXEncG.atP_append _ _ _ _ ht,QPBXTC.CLEx.toL,QPBXEncG.atP,i.isLt,↓reduceDIte,
        QPBXEncG.atP_nil]
    have hh := charge (as i) _ _ _ _ _ (hs.2.2 i).2.2 he hi
    rw [jump_eq root cells g he,(hs.2.2 i).1,Nat.mul_add]
    omega

end QAEncoder.Launch
