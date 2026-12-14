import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# FCCpre · logarithm power-of-two bound helper (`log_le_pow_two`)
-/

set_option autoImplicit false

noncomputable section

namespace PX.FC

theorem log_le_pow_two {x : ℝ} (hx : 0 < x) {k : ℕ} (h : x ≤ 2 ^ k) :
    Real.log x ≤ k * Real.log 2 := by
  rw [← Real.log_pow]; exact Real.log_le_log hx h

end PX.FC
