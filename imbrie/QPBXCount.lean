import imbrie.QPBX
import imbrie.QPBXHist

/-! # QPBXCount · `CountHyp` for `actualBX` (package BX)

Round QA (2026-12-07), package **BX**; log `QP_BX_log.md`.

`CountHyp (actualBX T F γ c) C_seed h_O h_B c_O c_B c_W` with explicit `C_seed` (CBOX), `h_O = hOf`,
`h_B = hBOf … M` (any `M`), and the three flow constants from the expansion hypothesis
`BXTheorem T F γ c`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open PX

namespace QPBX

variable {F : QPRun.RuleFam} {γ : ℝ} {T : QPT2Cat.T2Par} {c : Consts} {C θ0 β' : ℝ} {K : Count.Consts}

/-- **`CountHyp` for `actualBX`**: `box`, `hist_card`, `hist_bits` proved (`QPBXHist`), the flow
fields from `BXTheorem`. -/
theorem countHyp_actual (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hR1 : 4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) ≤ (F.bp.Cinv : ℝ)) {Cseed : ℕ}
    (hS : (F.bp.Cinv : ℝ) + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) + 2 ≤
      Cseed) (M : ℕ) (hB : BXTheorem T F γ c) :
    QPT2Code.CountHyp (actualBX T F γ c) Cseed (hOf F.par Cseed) (hBOf F.par Cseed M) c.cO c.cB c.cW :=
  ⟨box_actual h hR1 hS, hist_card_actual h hR1 hS, hist_bits_actual h hR1 hS M,
    (flow_actual hB).1, (flow_actual hB).2.1, (flow_actual hB).2.2⟩

end QPBX
