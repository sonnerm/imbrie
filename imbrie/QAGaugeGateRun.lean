import imbrie.QAGaugeGateBudget

/-! # Initial weight budget and start on broad distance profiles

The weight budget 4/ε is sufficient for rates up to 158, as
is any budget covering the initial step at the chosen profile.
-/

set_option autoImplicit false
noncomputable section

namespace QAGauge.Triangle

variable {Cφ Wc ε r0 : ℝ}

theorem broad_funds (hε : 0 < ε) (he : ε ≤ 1) (hc : 43000 ≤ Cφ) :
    4 ≤ 4 / ε ∧ 2 ≤ (4 / ε) * ε ^ ((158:ℝ) / Cφ) := by
  have hr := Real.rpow_le_rpow_of_exponent_ge hε he
    ((div_le_one (by linarith : 0 < Cφ)).2 (by linarith : (158:ℝ) ≤ Cφ))
  rw [Real.rpow_one] at hr
  have h1 : 4 ≤ 4 / ε := (le_div_iff₀ hε).2 (by linarith)
  have h2 := mul_le_mul_of_nonneg_left hr (show (0:ℝ) ≤ 4 / ε by positivity)
  rw [div_mul_cancel₀ _ hε.ne'] at h2
  exact ⟨h1,(by norm_num : (2:ℝ) ≤ 4).trans h2⟩

theorem broad_start (hε : 0 < ε) (he : ε ≤ 1) (hc : 43000 ≤ Cφ) (hW : 4 ≤ Wc)
    (hw : 2 ≤ Wc * ε ^ ((158:ℝ) / Cφ)) (hr : r0 ≤ 158) :
    2 ≤ funds Wc 0 ∧ 1 ≤ funds Wc 0 * ε ^ (r0 / Cφ) := by
  have hs := Real.rpow_le_rpow_of_exponent_ge hε he
    (div_le_div_of_nonneg_right hr (by linarith : 0 ≤ Cφ))
  have h := mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ Wc)
  simp only [funds,pow_zero,mul_one]
  constructor <;> linarith

end QAGauge.Triangle
