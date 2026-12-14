import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # A common sector budget for the concrete small-coupling regime -/

set_option autoImplicit false
noncomputable section

namespace QAJet

theorem small_ratio {ε q B : ℝ} (he : 0 < ε) (hu : ε ≤ 1/2)
    (hq : q ≤ ε ^ 159) (hB : 0 ≤ B) (hb : B ≤ (ε ^ 2)⁻¹) :
    q * B ≤ ε ^ 157 ∧ q * B ≤ 1/2 := by
  have hr : q * B ≤ ε ^ 157 := calc
    _ ≤ ε ^ 159 * (ε ^ 2)⁻¹ := mul_le_mul hq hb hB (by positivity)
    _ = ε ^ 157 := by rw [show 159 = 157 + 2 by rfl, pow_add]; field_simp
  exact ⟨hr, hr.trans ((pow_le_of_le_one he.le (hu.trans (by norm_num))
    (by norm_num : (157:ℕ) ≠ 0)).trans hu)⟩

end QAJet
