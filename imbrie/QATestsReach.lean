import imbrie.BirthGeometry

/-! # Hard visit predicate

Defines `HardVisit`, the predicate that an interval lies inside the chain and
consists entirely of hard sites.
-/

set_option autoImplicit false

namespace QATests

open ImbrieModel
open Birth.Geometry (Ival)

/-- A visit inside the chain, all of whose sites are hard. -/
def HardVisit (L : ℕ) (μ : ℤ → Bool) (V : Ival) : Prop :=
  0 ≤ V.lo ∧ V.hi < (L : ℤ) ∧ ∀ y : ℤ, V.lo ≤ y → y ≤ V.hi → μ (0 + y) = true

end QATests
