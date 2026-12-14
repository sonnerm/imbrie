import imbrie.QPConstExT2

/-! # QRM7W12 · M7 W12: the constant-record inequality `21 ≤ Bsh` at `ConstRec.new`

New file; no existing file edited. Log: `QR_M7_W12_log.md`.
The W12 assembly of `ClsBudgetsW` at F3g (`clsBudgetsW_F3g` and its instances) and the consumer wiring
(`clsLeavesCg_W12`, `clsSlotsg_W12`) were removed unused; `QRClsKP.clsBudgetsW_KP` and
`QRClsKP.clsSlotsg_KP` replace them. What stays is `bsh_new`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRM7

theorem bsh_new : (21 : ℝ) ≤ QRPC.ConstRec.new.Bsh := by
  show (21 : ℝ) ≤ 5282; norm_num

end QRM7
