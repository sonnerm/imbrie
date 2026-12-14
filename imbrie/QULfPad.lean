import imbrie.QUGSepT1

/-! # QULfPad · the (A5) guard bound `gk` at `F3` and `F3g` (worker QULf; log §2, F2)

Evaluates `QUGSep.gk` at the `F3` and generic `F3g` families (`gk_F3`, `gk_F3g`), where `G = 216`,
giving `216 * aT (k + 1)`. -/

set_option autoImplicit false

noncomputable section

namespace QULfPad

open ImbrieModel

/-- At `F3` the (A5) guard bound of history clock `k` is `216 a_{k+1}`. -/
theorem gk_F3 (P : DisorderLaw) (q : QXFinal3.Par) (k : ℕ) :
    QUGSep.gk (QXFinal3.F3 P q).par k = 216 * QPConstEx.aT (k + 1) := by
  show ⌊(216 : ℝ) * ((QPConstEx.aT (k + 1) : ℕ) : ℝ)⌋₊ = 216 * QPConstEx.aT (k + 1)
  have e : (216 : ℝ) * ((QPConstEx.aT (k + 1) : ℕ) : ℝ) = ((216 * QPConstEx.aT (k + 1) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [e, Nat.floor_natCast]

end QULfPad

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QULfPad
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open ImbrieModel

theorem gk_F3g (P : DisorderLaw) (q : QXFinal3.Par) (k : ℕ) :
    QUGSep.gk (QXFinal3.F3g Crec P q).par k = 216 * QPConstEx.aT (k + 1) := by
  show ⌊(216 : ℝ) * ((QPConstEx.aT (k + 1) : ℕ) : ℝ)⌋₊ = 216 * QPConstEx.aT (k + 1)
  have e : (216 : ℝ) * ((QPConstEx.aT (k + 1) : ℕ) : ℝ) = ((216 * QPConstEx.aT (k + 1) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [e, Nat.floor_natCast]

end QULfPad
