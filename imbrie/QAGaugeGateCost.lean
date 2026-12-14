import imbrie.QUNvRun

/-! # Birth operator variation between two runs -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator

namespace QAGauge.Triangle

variable {L : ℕ}

def birthDelta (T : QUNv.TwoRun L) (m : ℕ) (q : QUO2aRun.Trip) : ℝ :=
  ‖PX.RS.birthOp T.W'.P (T.zB m) q.1 q.2.1 - PX.RS.birthOp T.W.P (T.zA m) q.1 q.2.1‖

end QAGauge.Triangle
