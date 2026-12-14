import imbrie.FCGenLHyp

/-!
# FCGenLRun · start invariant at a general rate `λ` and budget `β` (FC round, item T1λ)

`startY_inv_withRq_ofL`: the start invariant of `startY` at the rule's window under
`LegalRunHypL P par n C θ0 β' K lam βb`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.FC

open MBL ImbrieModel PX PX.RP PX.SB
open Birth.Stage (Numerics)

section Gen
variable {P : Params} {par : PP.RegParams} {n : Numerics}
  {C θ0 β' : ℝ} {K : Count.Consts} {lam βb : ℝ}

/-- The start invariant of `startY` at the rule's window. -/
theorem startY_inv_withRq_ofL (h : LegalRunHypL P par n C θ0 β' K lam βb)
    (bp : BoxPar) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (o : ℤ) (L : ℕ) (plus : Config L) :
    RP.StartInv (RT.withRq bp P ω o) ω o par (I1YDefs.startY (RT.withRq bp P ω o) n ω o L par plus)
      (startReg (RT.withRq bp P ω o) n ω o L par) :=
  startY_inv_of (hypY_withRq bp o (h.hypY hω)) o L plus

end Gen

end PX.FC
