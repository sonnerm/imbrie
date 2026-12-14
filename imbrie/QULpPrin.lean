import imbrie.QULpDiam
import imbrie.QULkP
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QXFinal3

/-! # QULpPrin · QULk's local diameter `diamL` without local `FH.Adm` (worker QULp)

Round of 2026-12-07 21:00, item 3, row `QULp`; log `QU_LP_log.md` §1.

QULk's `PrinRestKF3.diamL` / `PrinRestKF3p.diamL` (the atoms of the LOCAL run at the principal's clock
`j ≥ 1` have diameter `≤ c_p a_{j+1}`) was previously reduced to local `FH.Adm` for some oracles.
`QULpDiam.allDiam_complL` proves the bound `617 a_{j+1}` without any admissibility of the local history, so:

* **`diamL_F3`**: the field `diamL` at `F3` for `617 ≤ c_p`, from `LegalRunHyp` alone (every `L`);
* **`prinRestKF3_of`**, **`prinRestKF3p_of`**: QULk's `PrinRestKF3` from QULd's `PrinRestD`, and
  `PrinRestKF3p` from QULm's `PrinRestDp` alone (without local `FH.Adm`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULp

open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun
open QPT1Price QPRLT1 QXFinal3

variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
  {Kc : Count.Consts} {cp : ℕ}

/-- **QULk's `diamL` at `F3`** (atoms of the local run at the principal's clock `j ≥ 1` of diameter
`≤ c_p a_{j+1}`), from `617 ≤ c_p` and `LegalRunHyp` only. -/
theorem diamL_F3 (hcp : 617 ≤ cp)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc) :
    ∀ L e r ω H μ j, RowWit (F3 P q) par' γ L e r ω H μ j → 1 ≤ j →
      QLPass.AllDiam (QULd.pF cp j) (runL (F3 P q) par' γ L e r (QPT2Moment.sample (coords e) ω) j).Y :=
  fun _ _ _ _ _ _ j hW _ =>
    QULk.allDiam_mono (allDiam_complL P q hL hW (Nat.le_succ j)) (Nat.mul_le_mul_right _ hcp)

/-- **QULk's `PrinRestKF3` from QULd's `PrinRestD` alone** (no local `FH.Adm`). -/
theorem prinRestKF3_of (hcp : 617 ≤ cp)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc) {D0 : ℕ}
    (hD : QULd.PrinRestD (F3 P q) par' γ D0) : QULk.PrinRestKF3 (F3 P q) par' γ cp D0 :=
  ⟨hD, diamL_F3 P q hcp hL⟩

/-- **QULk's `PrinRestKF3p` (positive volume) from QULm's `PrinRestDp` alone** (no local `FH.Adm`). -/
theorem prinRestKF3p_of (hcp : 617 ≤ cp)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc) {D0 : ℕ}
    (hD : QULm.PrinRestDp (F3 P q) par' γ D0) : QULk.PrinRestKF3p (F3 P q) par' γ cp D0 :=
  ⟨hD, fun L e r ω H μ j hW _ hj => diamL_F3 P q hcp hL L e r ω H μ j hW hj⟩

end QULp

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QULp
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun
open QPT1Price QPRLT1 QXFinal3
variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
  {Kc : Count.Consts} {cp : ℕ}

theorem diamL_F3g (hcp : 617 ≤ cp)
    (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc) :
    ∀ L e r ω H μ j, RowWit (F3g Crec P q) par' γ L e r ω H μ j → 1 ≤ j →
      QLPass.AllDiam (QULd.pF cp j) (runL (F3g Crec P q) par' γ L e r (QPT2Moment.sample (coords e) ω) j).Y :=
  fun _ _ _ _ _ _ j hW _ =>
    QULk.allDiam_mono (allDiam_complLg P q hL hW (Nat.le_succ j)) (Nat.mul_le_mul_right _ hcp)

end QULp
