import imbrie.QUNvNF

/-! # The only additional atom cost in a completed pass is the promoted part -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX.PW

namespace QAExcess
variable {L : ℕ}

abbrev Short (P : PX.Params) (Y : GState L) := ↥(QULocNF.shortN P Y.st (QUNv.lF P Y))

end QAExcess
