import imbrie.AJGood

/-! # I1ZInst · zero disorder sample `ωzero`

Round `i1c`, worker Z1. Log `I1Z_log.md`.

* **`ωzero`**: the sample with every coordinate `0`, together with
  `ωzero_unit : AJGood.UnitBox ωzero`. -/

set_option autoImplicit false

noncomputable section

namespace I1ZInst

open ImbrieModel

/-- The sample with every coordinate zero. -/
def ωzero : Disorder := (fun _ => 0, (fun _ => 0, fun _ => 0))

theorem ωzero_unit : AJGood.UnitBox ωzero := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> norm_num [ωzero, transverse, field, bond]

end I1ZInst
