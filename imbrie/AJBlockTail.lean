import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Dist

/-! # Local block changes of a weak frame -/

namespace ImbrieModel.AJBlockTail

variable {L : ℕ}

/-- Radius of the complete block window, measured from the observed site. -/
def blockRadius (S : Finset (Fin L)) (i : Fin L) : ℕ :=
  S.sup (fun j => Nat.dist i j)

end ImbrieModel.AJBlockTail
