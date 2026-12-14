import imbrie.AJGood

/-! # I1ZInvInst · one-site hard disorder sample `ωhard`

Round `i1c`, worker Z1. Log `I1Z_log.md` §Z-4.

* **`ωhard`**: the one-site hard sample (`Γ_0 = 1`, no field, no bond), together with
  `ωhard_unit : AJGood.UnitBox ωhard`. -/

set_option autoImplicit false

noncomputable section

namespace I1ZInvInst

open ImbrieModel

/-- The one-site hard sample: `Γ_0 = 1 ≥ τ_0 = 1/2`, no field, no bond. -/
def ωhard : Disorder := (fun _ => 0, (fun _ => 1, fun _ => 0))

theorem ωhard_unit : AJGood.UnitBox ωhard := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> norm_num [ωhard, transverse, field, bond]

end I1ZInvInst
