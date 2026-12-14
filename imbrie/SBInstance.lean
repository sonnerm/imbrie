import imbrie.PrefixInventoryStep
import imbrie.RPPrefix

/-! # SB · numeric helpers and sample `ωsoft` for the start instance

Provides the prefix scale `tnv`, `εnv`, the growth bound `growth_one_ge`, the cutoff profile bound
`witness_profile`, `aP_one`, and the one-site soft sample `ωsoft`. -/

noncomputable section
open scoped Classical

namespace PX.SB

open MBL ImbrieModel PX.RP.NVP
open Birth.Stage (Cutoff)
open ImbrieModel.Prefix.Inventory (growth)

/-- `t = 1/(16 G^4)`, `G = growth 1`; the prefix's `ε` is `t^4`. -/
def tnv : ℝ := 1 / (16 * growth 1 ^ 4)

theorem growth_one_ge : 1 ≤ growth 1 := by
  unfold growth
  have : 1 ≤ Real.exp (12 * 1) := Real.one_le_exp (by norm_num)
  linarith

theorem tnv_pos : 0 < tnv := by
  unfold tnv; have := growth_one_ge; positivity

theorem tnv_le : tnv ≤ 1 / 16 := by
  unfold tnv
  have h : 1 ≤ growth 1 ^ 4 := one_le_pow₀ growth_one_ge
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The `ε` of the instance. -/
def εnv : ℝ := tnv ^ 4

theorem εnv_pos : 0 < εnv := by unfold εnv; have := tnv_pos; positivity

theorem aP_one : aP 1 = 4 := by
  show PX.CrowdInst.a1 2 = 4
  have := PX.CrowdInst.a1_even 0
  simpa using this

theorem witness_profile (u : ℝ) : |Cutoff.witness.χ u| ≤ 1 := by
  show |Real.smoothTransition (u ^ 2 - 1)| ≤ 1
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- The one-site sample with a soft letter: `Γ_0 = 1/4 < τ_0 = 1/2`, no field, no bond. -/
def ωsoft : Disorder := (fun _ => 0, (fun _ => 1 / 4, fun _ => 0))

end PX.SB
