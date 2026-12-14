import Mathlib.Data.Nat.Notation

/-!
# I1XReach: integer schedule `Sch` and step constant `Sch.c`

Source: `imbrie/i1_structure.md` (IS) §5.3 (RS 1.1: `a_k ≥ 1`; `C_inv`, `K_cmp` integers;
`c = C_inv + K_cmp + 3`). Log: `imbrie/I1X_log.md`.
-/

set_option autoImplicit false

namespace I1XScript

/-- A schedule with integer constants (RS 1.1: `a_k ≥ 1`; `C_inv`, `K_cmp` integers). -/
structure Sch where
  a : ℕ → ℕ
  a_pos : ∀ k, 1 ≤ a k
  Cinv : ℕ
  Kcmp : ℕ

namespace Sch

variable (s : Sch)

/-- `C_inv + K_cmp + 3`. -/
def c : ℕ := s.Cinv + s.Kcmp + 3

end Sch

end I1XScript
