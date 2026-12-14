import imbrie.I1RLDefs
import imbrie.QAGaugeShift
import imbrie.QUNearDef

/-! # The cost of one table when exterior shifts are carried

The marked parts of the assigned atoms are added. This leaves only
the incoming excess and the pending motion to pay for a table,
including in the noncanonical frozen mode.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL PX.PW I1RLDefs QUNear
namespace QAGauge
variable {L : ℕ} {Z Z' : GState L}

def residual (E : LocIso (UL L) Z Z') (i : Z.st.aIdx) (f : Config L → ℝ) : ℝ :=
  ‖(Z'.st.atom (eaU E i)).op - (Z.st.atom i).op - shiftOp f‖

def assignedTo (g : GData Z) (τ : g.tIdx) : Finset Z.st.aIdx := Finset.univ.filter fun i => g.asgA i = some τ

theorem assignedTo_iff (g : GData Z) (τ : g.tIdx) (i : Z.st.aIdx) :
    i ∈ assignedTo g τ ↔ g.asgA i = some τ :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

end QAGauge
