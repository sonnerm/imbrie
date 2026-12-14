import imbrie.PXStrong

/-! # PX · `δ_k(L) → 0` (work order, run level, `δk_tendsto`) -/

noncomputable section
open scoped Classical

namespace PX

section RunLevel
variable (P : Params) (θ0 : ℝ) (hP : P.Valid) (hS : P.Small θ0)
include hP hS

theorem δk_tendsto (L' : ℕ) :
    Filter.Tendsto (fun k => P.δk L' k) Filter.atTop (nhds 0) := by
  have hq0 : 0 ≤ P.qstar := by
    unfold Params.qstar Params.Γ
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hP.ε_pos.le _)
  have hq1 : P.qstar < 1 := lt_of_le_of_lt hS.q (by linarith [hS.θ_le])
  have ha : Filter.Tendsto P.a Filter.atTop Filter.atTop := hP.a_mono.tendsto_atTop
  have h1 : Filter.Tendsto (fun k => P.qstar ^ P.a k) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp ha
  have := (h1.const_mul (2 * (L' : ℝ))).div_const (1 - P.qstar)
  simpa [Params.δk, mul_assoc] using this

end RunLevel

end PX
