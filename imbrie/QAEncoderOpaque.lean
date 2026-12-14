import imbrie.QAEncoderPrices

/-! Sum of opaque charges. A cut replaces an entire subtree by the hull
of the full operator at the cut. An uncut note adds no charge. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace QAEncoder.Opaque
variable {L : ℕ}

def fund (cut : QPBXM.Note L → Bool) : QPBXTC.CEx L → ℕ
  | e@(.tex _) | e@(.leaf ..) | e@(.res ..) => hull e
  | .pinch e | .offd e | .conj _ e => fund cut e
  | s@(.note m e) => if cut m then hull s else fund cut e
  | .word _ e _ es | .shell _ _ _ e _ _ es => fund cut e + ∑ k, fund cut (es k)

def total : QPBXTC.CLEx L → ℕ
  | .opq e => hull e
  | .un _ _ _ _ a => total a
  | .word _ _ _ _ a _ _ _ _ as | .shell _ _ _ _ _ _ a _ _ _ _ _ as =>
      total a + ∑ i, total (as i)

/-- The total does not depend on which labels are chosen. -/
theorem total_eq (cut : QPBXM.Note L → Bool) :
    ∀ e, ∀ a ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) e, total a = fund cut e
  | .tex _, _, h | .leaf .., _, h | .res .., _, h => by
    obtain rfl := List.mem_singleton.mp h; rfl
  | .offd e, _, h | .pinch e, _, h | .conj _ e, _, h => by
    obtain ⟨_, _, b, he, rfl⟩ := QPBXLabInj.mem_unItems h
    exact total_eq cut e b he
  | .note m e, _, h => by
    rw [QPBXTC.labelingsC] at h
    split at h
    · rename_i hy
      obtain rfl := List.mem_singleton.mp h
      rw [fund, ite_eq_left (show cut m = true from hy)]
      rfl
    · rename_i hn
      obtain ⟨_, _, b, he, rfl⟩ := QPBXLabInj.mem_unItems h
      rw [fund, ite_eq_right (show ¬cut m = true from hn)]
      exact total_eq cut e b he
  | .word _ e _ es, _, h => by
    obtain ⟨_, _, _, _, _, _, he, _, hes, rfl⟩ := QPBXLabInj.mem_labelingsC_word h
    exact congrArg₂ (· + ·) (total_eq cut e _ he)
      (sum_congr rfl fun i _ => total_eq cut (es i) _ (hes i))
  | .shell _ _ _ e _ _ es, _, h => by
    obtain ⟨_, _, _, _, _, _, he, _, hes, rfl⟩ := QPBXLabInj.mem_labelingsC_shell h
    exact congrArg₂ (· + ·) (total_eq cut e _ he)
      (sum_congr rfl fun i _ => total_eq cut (es i) _ (hes i))

end QAEncoder.Opaque
