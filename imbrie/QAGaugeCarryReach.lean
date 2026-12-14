import Mathlib.Basic.Real.Basic

/-! # Rescaled distance weight for track charges -/

set_option autoImplicit false
noncomputable section

namespace QAGauge.Track
variable {L : ℕ}

def ψ (z : ℤ) (Cφ : ℝ) (y : Fin L) := |(((y.val : ℤ) - z : ℤ) : ℝ)| / Cφ

end QAGauge.Track
