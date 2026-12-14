import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Initial budget lower bound -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace QADual
variable {W ε us C : ℝ}

theorem start_money (he : 0 < ε) (hu : ε ≤ 1) (hC : 100000 ≤ C)
    (hr : us ≤ 159) (hm : 2/ε ≤ W) :
    2 ≤ W ∧ 1 ≤ W * ε^(us/C) := by
  have h2 : 2 ≤ 2/ε := (le_div_iff₀ he).2 (by linarith)
  have hc : 0 < C := by linarith
  have hp : ε ≤ ε^(us/C) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge he hu
      (show us/C ≤ 1 by rw [div_le_iff₀ hc]; linarith)
  have hw : 2/ε * ε = 2 := div_mul_cancel₀ _ he.ne'
  exact ⟨h2.trans hm,(show 1 ≤ 2/ε * ε by linarith).trans
    (mul_le_mul hm hp he.le (by linarith))⟩

end QADual
