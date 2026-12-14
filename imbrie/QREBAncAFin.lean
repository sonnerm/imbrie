import imbrie.QREBAncA
import imbrie.QREBAncB

/-! # QREBAncAFin · W2-A: `FlLocalStmt` (with W2-B's `spineReorder`) -/

namespace QREBAnc

/-- **W2-A**: locality of both rule-3 encoders for the restricted reach. -/
theorem flLocal : FlLocalStmt := flLocal_of_reorder spineReorder

end QREBAnc
