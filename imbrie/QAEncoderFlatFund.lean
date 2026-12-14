import imbrie.QAEncoderFlat
import imbrie.QAEncoderOpaque

/-! # The opaque part of a packed term

At an uncut note the largest possible charge is the larger of the
charge of its children and the full footprint of the note itself.
A packed note has a unique labelling. Its value is the physical
operator stored at that note.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace QAEncoder.Flat
open Opaque (total hull)
variable {L : ℕ} (cut : QPBXM.Note L → Bool)

def fund : QPBXTC.CEx L → ℕ
  | e@(.tex _) | e@(.leaf ..) | e@(.res ..) => hull e
  | .pinch e | .offd e | .conj _ e => fund e
  | s@(.note m e) => if cut m then hull s else max (hull s) (fund e)
  | .word _ e _ es | .shell _ _ _ e _ _ es => fund e + ∑ k, fund (es k)

theorem quiet_value : ∀ e : QPBXTC.CEx L, ∀ a ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) e,
    Quiet a → a.lEvalC = QPBXTC.CEx.ceval e
  | .tex _, _, h, _ | .leaf .., _, h, _ | .res .., _, h, _ => by
    obtain rfl := List.mem_singleton.mp h
    rfl
  | .pinch e, _, h, hq | .offd e, _, h, hq | .conj _ e, _, h, hq => by
    obtain ⟨_,_,a,ha,rfl⟩ := QPBXLabInj.mem_unItems h
    rw [QPBXTC.CLEx.lEvalC,hq.2.1,Monomial.empty,quiet_value e _ ha hq.2.2]
    rfl
  | .note m e, _, h, hq => by
    rw [QPBXTC.labelingsC] at h
    split at h
    · obtain rfl := List.mem_singleton.mp h; rfl
    · obtain ⟨_,_,a,ha,rfl⟩ := QPBXLabInj.mem_unItems h
      rw [QPBXTC.CLEx.lEvalC,hq.2.1,Monomial.empty,quiet_value e _ ha hq.2.2]
      rfl
  | .word c e n es, _, h, hq => by
    obtain ⟨_,a,_,_,as,_,ha,_,hs,rfl⟩ := QPBXLabInj.mem_labelingsC_word h
    simp only [QPBXTC.CLEx.lEvalC,hq.1,fun i => (hq.2.2 i).1, Monomial.empty, quiet_value e a ha hq.2.1,
      fun i => quiet_value (es i) (as i) (hs i) (hq.2.2 i).2]
    rfl
  | .shell .., _, h, hq => by
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := QPBXLabInj.mem_labelingsC_shell h
    exact False.elim hq

theorem amount : ∀ e : QPBXTC.CEx L, ∀ a ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) e,
    total (slim a) ≤ fund cut e
  | .tex _, _, h | .leaf .., _, h | .res .., _, h => by
    obtain rfl := List.mem_singleton.mp h; exact le_rfl
  | .pinch e, _, h | .offd e, _, h | .conj _ e, _, h => by
    obtain ⟨_,_,a,ha,rfl⟩ := QPBXLabInj.mem_unItems h
    exact amount e a ha
  | .note m e, _, h => by
    rw [QPBXTC.labelingsC] at h
    split at h
    · rename_i hc
      obtain rfl := List.mem_singleton.mp h
      rw [fund,ite_eq_left (show cut m = true from hc)]
      exact le_rfl
    · rename_i hc
      obtain ⟨w,_,a,ha,rfl⟩ := QPBXLabInj.mem_unItems h
      rw [fund,ite_eq_right (show ¬cut m = true from hc)]
      change total (slim (.un (.note m) ∅ w.1 w.2 a)) ≤ _
      by_cases hq : Quiet a
      · rw [flat_note _ _ _ hq]
        change QPBXFlow.hullLen (QPBXEncF.ndS a.lEvalC) ≤ _
        rw [quiet_value cut e a ha hq]
        exact le_max_left _ _
      · rw [live_note _ _ _ hq]
        exact (amount e a ha).trans (le_max_right _ _)
  | .word _ e _ es, _, h => by
    obtain ⟨_,a,_,_,as,_,ha,_,hs,rfl⟩ := QPBXLabInj.mem_labelingsC_word h
    rw [slim,total,fund]
    exact Nat.add_le_add (amount e a ha) (sum_le_sum fun i _ => amount (es i) (as i) (hs i))
  | .shell _ _ _ e _ _ es, _, h => by
    obtain ⟨_,a,_,_,as,_,ha,_,hs,rfl⟩ := QPBXLabInj.mem_labelingsC_shell h
    rw [slim,total,fund]
    exact Nat.add_le_add (amount e a ha) (sum_le_sum fun i _ => amount (es i) (as i) (hs i))

end QAEncoder.Flat
