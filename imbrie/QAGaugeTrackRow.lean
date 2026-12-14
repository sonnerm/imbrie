import imbrie.QFEcFrz
import imbrie.QFEgNeed

/-! # Frozen pair of runs on a formal row -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QAGauge.Track

abbrev pair (ρ : QPFRow.FormalRow) (x y : ρ.κ → ℝ) :=
  QFEcFrz.two ρ (QUO2aRun.modeOf ρ.tst) (QFEgNeed.baseFr (QRRA.routeAC ρ) x) x y

end QAGauge.Track
