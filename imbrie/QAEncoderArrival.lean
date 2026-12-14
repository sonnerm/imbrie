import imbrie.QAEncoderTrace

/-! # Appendivity of tape residuals -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QAEncoder.Trace

theorem residual_append (s t : Tape) (E : Finset ℤ) :
    residual (s ++ t) E =
      ((residual s E).1 + (residual t (residual s E).2).1, (residual t (residual s E).2).2) := by
  induction s generalizing E with
  | nil => simp [residual]
  | cons e s ih => cases e <;> simp only [List.cons_append, residual, ih, Nat.add_assoc]

end QAEncoder.Trace
