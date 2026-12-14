import imbrie.QAInsideGraph

/-! # Exact QLIOM with the restricted auxiliary masks -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

-- This specializes the auxiliary estimates only. The theorem below checks
-- the result directly against the original, imported ExactQStatement.
run_cmd Lean.Elab.Command.liftCoreM (QAInside.Specialize.replay ``QAInside.criterion)

namespace QAInside

theorem localization (P : ImbrieModel.DisorderLaw) :
    ImbrieModel.QCurrentExact.ExactQStatement P := by
  refine QAInside.Proof.QAInside.criterion ?_ P
  intro e r y h
  exact (of_decide_eq_true h).1

end QAInside

#print axioms QAInside.localization

