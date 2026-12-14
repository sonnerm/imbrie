import imbrie.QFGeoExit

/-! # Visible positive atoms in the Type II readout

Defines `visiblePos`, the set of positive atoms of a state that are visible to a
local isomorphism for a formal row.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

open PX.PW

namespace QAGauge

def visiblePos (ρ : QPFRow.FormalRow) {Y Y' : GState ρ.L} (E : I1RLDefs.LocIso (QUNear.UL ρ.L) Y Y') :
    Finset Y.st.aIdx :=
  Finset.univ.filter fun j => (Y.st.atom j).IsPos ∧ QFGeoExit.Sees ρ E j

end QAGauge
