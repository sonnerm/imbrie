import imbrie.QUY2Erase
import imbrie.QUY2Count

/-! # QUY2Iface · monotonicity of `C_E` and the constant rows of `QUY2`

Round QA against upstream (2026-12-07), worker **QUY2**. Log: `imbrie/QU_Y2_log.md`.

Provides `CE_mono` (`CE k V ≤ CE k V'` for `V ≤ V'`) and `const_rows` (`VcT ≤ VT2 ∧ CE k VcT ≤ CET2`
from `CE k VT2 ≤ CET2`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open QUY2Count QUY2Erase

namespace QUY2Iface

/-- `C_E` is monotone in `V`. -/
theorem CE_mono (k : YConsts) {V V' : ℝ} (h : V ≤ V') : CE k V ≤ CE k V' := by
  unfold CE
  have : V * k.n0 ≤ V' * k.n0 := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
  linarith

/-- **The constant rows of `goal4_of_iface` for these inputs**: `V_T ≤ V` (proved) and
`CE k V_T ≤ C_E` whenever the paper's `C_E` at `V = 317/266` is `≤ C_E` (CONST's evaluation
`34262.74 ≤ 34263 = CET2`, EC l.174, for the T\* values of the deletion-set constants `k`). -/
theorem const_rows (k : YConsts) (hCE : CE k QPConstEx.VT2 ≤ QPConstEx.CET2) :
    VcT ≤ QPConstEx.VT2 ∧ CE k VcT ≤ QPConstEx.CET2 :=
  ⟨VcT_le_VT2, (CE_mono k VcT_le_VT2).trans hCE⟩

end QUY2Iface
