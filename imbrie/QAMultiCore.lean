import imbrie.QPRLKey

/-!
# Core rows with changes in more than one block

Intermediate configuration changing the spins inside the chosen block in the
exterior context of the first label.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL PX.RS

namespace QAMultiCore

/-- The second inside label in the exterior context of the first. -/
def middle {L k : ℕ} (r : QPRLK.RowKey'')
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)) : Config L :=
  fun i => if i ∈ clip L (I1OpStep.tB τ) then QPRLT1.labL r.1.2.2.2 i else QPRLT1.labL r.1.2.2.1 i

end QAMultiCore
