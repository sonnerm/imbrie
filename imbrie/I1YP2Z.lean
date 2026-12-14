import imbrie.I1YDefs
import imbrie.I1YInvB
import imbrie.I1YP2

/-! # I1YP2Z · the `startY` start invariant with `P2MY` discharged (stage Y-2)

Round `i1c`, worker Z2. Log `I1Y_log.md` §2.

* **`startY_inv_hyp`**: the start invariant of `startY` with the hypothesis `P2MY` discharged: what
  remains is `SB.Hyp` and the inventory (`InvRY`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1YP2Z

open MBL ImbrieModel PX PX.SB I1YDefs I1YInvB I1YP2
open Birth.Stage (Numerics)

/-- **`startY` satisfies the start invariant under `SB.Hyp` and the inventory of the paper's
roster.** -/
theorem startY_inv_hyp {P : Params} {par : PP.RegParams} {n : Numerics} {C : ℝ} {ω : Disorder}
    {o : ℤ} {L : ℕ} {plus : Config L} (h : Hyp P par n C ω)
    (hI : InvRY P (sOutY P n ω o L) (sOrigsY P n ω o L)) :
    RP.StartInv P ω o par (startY P n ω o L par plus) (startReg P n ω o L par) :=
  startY_inv h (p2mY_of_hyp h) hI

end I1YP2Z
