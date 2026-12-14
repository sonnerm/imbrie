import imbrie.QAEncoderGuide
import imbrie.QAEncoderSlots

/-! # Jumps paid by one guide

At an ordinary commutator the path guide incurs zero colleague jumps.
At a carrier word it pays precisely the changes of the actual reading
point on the connector's own tracked sites. Both statements hold for
every cell mask, including the 3Q mask.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL

namespace QAEncoder.Thread
variable {L : ℕ} {o : Bool} {u v : Config L} {J : Finset ℤ} {g : QPBXEncF.Gd}

/-- The exact jump in `facW3`, with the guide and mask based at the child. -/
def jump (g : QPBXEncF.Gd) (N : Finset (Fin L)) (U : Finset ℤ)
    (S : Finset (Fin L)) (a : QPBXTC.CLEx L) : Finset ℤ :=
  (g.chI [] \ QPCodex.CellRule.dropped N U a.toL) ∩ (QPBXT.img S ∪ QPBXEncF.usubF a.toL)

theorem no_jump {a : QPBXTC.CLEx L} (hc : Colleague a) (h : Program a o ∅ g u v)
    (N : Finset (Fin L)) (U : Finset ℤ) (S : Finset (Fin L)) : jump g N U S a = ∅ := by
  cases a with
  | shell => simp [jump, h.1]
  | _ => cases hc

theorem jump_connector {a : QPBXTC.CLEx L} (hc : Connector a) (h : Program a o J g u v)
    (N : Finset (Fin L)) (U : Finset ℤ) : jump g N U ∅ a = J ∩ QPBXEncF.usubF a.toL := by
  cases a with
  | opq => simp [jump, QPBXTC.CLEx.toL, QPBXEncF.usubF, QPBXT.img]
  | un k =>
    cases k with
    | note =>
      obtain ⟨_, _, hh, _⟩ := h
      simp [jump, QPBXTC.CLEx.toL, QPCodex.CellRule.dropped, hh.2.2.2, QPBXT.img]
    | _ => cases hc
  | _ => cases hc

end QAEncoder.Thread
