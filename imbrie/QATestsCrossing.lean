import imbrie.QPConstExGeom

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open QPConstEx

theorem collar_exact (s : ℕ) : (parT.cfg s).collar = 8 * aT (s+1) := by
  change ⌈(8:ℝ) * aT (s+1)⌉₊ = 8 * aT (s+1)
  have hs : ⌈((8*aT (s+1):ℕ):ℝ)⌉₊ = 8 * aT (s+1) := Nat.ceil_natCast _
  push_cast at hs
  exact hs

end QATests
