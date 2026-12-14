import imbrie.QUP4Step

/-! # Strong-step transport with independent physical frames -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL Matrix PX.PW

namespace QAExcess
variable {L : ℕ} {Z Z' : GState L} {P P' : PX.Params}
  (R : PP.Reg) (bs : List QUO2aRun.Trip) (tr tr' : Fin bs.length → unitaryGroup (Config L) ℂ)

local notation "G" => QUO2aRun.stepDataT P Z R bs tr
local notation "G'" => QUO2aRun.stepDataT P' Z' R bs tr'

def Ordered {Z : GState L} (g : GData Z) (t : g.tIdx) (B : Finset (Fin L)) : Prop :=
  (g.Atab t).IsHermitian ∧
    (QUO2aRun.outAtom g (fun _ => false) (.inr t)).op = QUO2aRun.canonTab B (g.Atab t)

def pendPrice (Ψ : I1OpStep.TIx L bs → QPGauge.Phase (Config L)) (τ : I1OpStep.TIx L bs) : ℝ :=
  ‖QPGauge.cj (Ψ τ).U (QUP4Step.pendSum G' τ) - QUP4Step.pendSum G τ‖

end QAExcess
