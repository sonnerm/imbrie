import imbrie.GFT1

/-!
# GFStart · the canonical start is a metadata start (GF round)

Design: `GF_design.md` §3.6. Work order: `GF_workorder.md` item T1.

`fstartY` at the rule's mask is `strip (startY …)` (`FC.strip_startY`); `startY` satisfies the rule's
start invariant under `HypY` (`FC.startY_inv_of`: `RP.StartInv`, i.e. `GInv` = `WellFormed`, `GHist`,
`PendWF`, … and `RInv` against `startReg`, whose formal part is `reg0`, `I1OpStart.cc_startReg`). The
roster invariant is the metadata part of (J2), (J3), (J4) or (J0), `GHist.pendGF`, `PendWF.p2`,
`PendWF.p3`; `strip` keeps the state and the origins.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.GF

open MBL ImbrieModel PX.FC
open Birth.Stage (Numerics)

/-- **T1. The canonical start at the rule's mask is a metadata start**, under `HypY`. -/
theorem startM_fstartY {P : Params} {par : PP.RegParams} {n : Numerics} {C : ℝ} {ω : Disorder}
    (h : HypY P par n C ω) (o : ℤ) (L : ℕ) (plus : Config L) :
    StartM P (fstartY P n (SB.mask n ω) ω o L plus) I1Geom.reg0 :=
  gfT1_start h o L plus

end PX.GF
