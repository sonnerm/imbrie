import imbrie.QAEncoderFlat

/-! The packed expression has the identical list of marked rows. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL

namespace QAEncoder.Flat
variable {L : ℕ} (p : ℕ → Config L) (v : QPT2Cat.KRow → ℝ)

theorem silent : ∀ {a : QPBXTC.CLEx L}, Quiet a → QPBXT.shellRows p v a.toL = []
  | .opq _, _ => rfl
  | .un k _ _ _ _, h => by
    have he := silent h.2.2
    cases k <;> simp only [QPBXTC.CLEx.toL,QPBXT.shellRows,he,List.nil_append]
    exact False.elim h.1
  | .word .., h => by
    simp only [QPBXTC.CLEx.toL,QPBXT.shellRows,silent h.2.1,fun i => silent (h.2.2 i).2,
      List.ofFn_const,List.flatten_replicate_nil,List.append_nil]
  | .shell .., h => False.elim h

theorem same_rows : ∀ a : QPBXTC.CLEx L, QPBXT.shellRows p v (slim a).toL = QPBXT.shellRows p v a.toL
  | .opq _ => rfl
  | .un k S z z' a => by
    rcases cases_node k S z z' a with h | ⟨⟨_,rfl⟩,_,hq,h⟩
    · rw [h]
      cases k <;> simp only [QPBXTC.CLEx.toL,QPBXT.shellRows,same_rows a]
    · simp only [h,QPBXTC.CLEx.toL,QPBXT.shellRows,silent p v hq,pack,List.nil_append]
  | .word .. | .shell .. => by simp only [slim,QPBXTC.CLEx.toL,QPBXT.shellRows,same_rows]

theorem kept (a : QPBXTC.CLEx L) (keep : QPBXT.SInfo L → QPT2Cat.KRow → Bool) :
    QPBXT.keptRowsOf p v keep (slim a).toL = QPBXT.keptRowsOf p v keep a.toL := by
  simp only [QPBXT.keptRowsOf,same_rows]

end QAEncoder.Flat
