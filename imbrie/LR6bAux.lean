import imbrie.FHDefs
import imbrie.PPA5Constants

/-! # LR6bAux · monotonicity of `gl` for `FPar.ofReg` (item LR6b)

Log `LR_B_log.md`. `Monotone (FPar.ofReg par).gl` from `par.G > 0`.
-/

set_option autoImplicit false

noncomputable section

namespace PX.LR

open PX PX.FH

theorem gl_ofReg_mono (par : PP.RegParams) : Monotone (FPar.ofReg par).gl := by
  intro t t' h
  show ⌊par.G * (t : ℝ)⌋₊ ≤ ⌊par.G * (t' : ℝ)⌋₊
  exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left (by exact_mod_cast h)
    (PP.A5Constants.G_pos par).le)

end PX.LR
