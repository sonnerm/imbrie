import imbrie.PXNormR

/-! # Ordinary sector expenditure at the first promotion -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL

namespace QAPair
variable {L : ℕ}

theorem pinch_move (x y : Op L) : ‖PX.pinch y - PX.pinch x‖ ≤ ‖y - x‖ := by
  have he : PX.pinch y - PX.pinch x = PX.pinch (y - x) := by
    ext s t
    by_cases h : s = t <;> simp [PX.pinch, h]
  rw [he]
  exact PX.NormR.norm_pinch_le _

end QAPair
