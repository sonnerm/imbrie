import imbrie.QPGeoFzDef

/-! # Distance from a coordinate channel to the affected set -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QAGauge

section Triangle

variable {y : ℤ}

theorem distK_to_affected (c : QPT2Cat.T2Class) (h : QPT2Cat.KRow) (k : ℤ × Fin 3) (hy : y ∈ QPGeoFz.S0 c h) :
    QPGeoFz.distK c h k ≤ |((k.1-y : ℤ) : ℝ)| := by
  have hd : QPGeoFz.distK c h k ≤ (QPGeoFz.dS (QPGeoFz.S0 c h) k.1 : ℝ) := by
    unfold QPGeoFz.distK
    split
    · exact Nat.cast_le.2 (min_le_left _ _)
    · exact le_rfl
  refine hd.trans ((Nat.cast_le.2 (QPGeoFz.dS_le hy)).trans_eq ?_)
  norm_cast
  simp

end Triangle

end QAGauge
