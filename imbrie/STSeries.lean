import imbrie.SLLegal

/-! # ST · start parameters at `PSJ`

`K_PSJ`: `SB.K PSJ = a_0 − 1 = 15` prefix stages.
`u_le_tS`: `u = ε_S^{1/4} ≤ t_S`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.ST

open PX.SB PX.SL

/-- `SB.K PSJ = a_0 − 1 = 15` prefix stages. -/
theorem K_PSJ : K PSJ = 15 := by show aS 1 - 1 = 15; rw [aS_one]

/-- `u = ε_S^{1/4} ≤ t_S`. -/
theorem u_le_tS : εS ^ (1 / 4 : ℝ) ≤ tS := by
  have h4 : εpre ^ (1 / 4 : ℝ) = tS := by
    unfold εpre
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast tS_pos.le (by norm_num)
  rw [← h4]
  exact Real.rpow_le_rpow εS_pos.le (min_le_right _ _) (by norm_num)

end PX.ST
