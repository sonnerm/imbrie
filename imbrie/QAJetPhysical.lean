import imbrie.QRS4CInv

/-! # The physical budget for all remaining prefix names on a hard field line -/

set_option autoImplicit false
noncomputable section

namespace QAJet

def prefixSec (ε : ℝ) : QRS4C.Sec := ⟨ε ^ 155, ε ^ 155, ε ^ 155⟩

end QAJet
