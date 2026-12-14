import imbrie.QAGaugeWindowLayer
import imbrie.QAGaugeWindowCap

/-! # Shell radius mass and local reference norm

Aggregate radius mass of the accepted shells of a seed and the norm
bound on its local reference operator.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open PX PX.PW

namespace QAGauge

variable {L : ℕ}

def shellMass (P : Params) (Y : GState L) (i : Y.st.ord.idx) :=
  ∑ a ∈ QUNv.fib P Y i, radius a

def refNorm (Y : GState L) (i : Y.st.ord.idx) :=
  ∑ j ∈ touching Y i, ‖(Y.st.atom j).op‖

theorem ref_le (Y : GState L) (i : Y.st.ord.idx) :
    ‖refOn Y.st (layerSites Y.st i)‖ ≤ refNorm Y i :=
  norm_sum_le _ _

end QAGauge
