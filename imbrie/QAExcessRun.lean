import imbrie.QAExcessStep
import imbrie.QUNvRun

/-! # A cumulative comparison for the reference of the two physical runs -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL PX.PW PX.RS QUNv

namespace QAExcess
variable {L : ℕ} (T : TwoRun L)

abbrev Frames := ∀ j : ℕ, I1OpStep.TIx L (T.bs j) → QPGauge.Phase (Config L)

structure Conditions (d : Fin L) (N : ℕ) : Prop where
  modes : ∀ j < N, T.cnj j = fun _ => false
  clear : ∀ j < N, ∀ τ : I1OpStep.TIx L (T.bs j), d ∉ clip L (I1OpStep.tB τ)
  first : ∀ j < N, ∀ τ : I1OpStep.TIx L (T.bs j),
    Ordered (QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)) τ (clip L (I1OpStep.tB τ))
  second : ∀ j < N, ∀ τ : I1OpStep.TIx L (T.bs j),
    Ordered (QUO2aRun.stepDataT T.W'.P (T.zB j) (T.reg j) (T.bs j) (T.tB j)) τ (clip L (I1OpStep.tB τ))

/-- The ordinary records can be matched afresh at each clock.
This keeps the previous atom assignment, including all field coefficients. -/
def rematch {Y Y' : GState L} (a o : I1RLDefs.LocIso (QUNear.UL L) Y Y') :
    I1RLDefs.LocIso (QUNear.UL L) Y Y' :=
  { o with ea := a.ea, ea_kind := a.ea_kind, ea_book := a.ea_book }

end QAExcess
