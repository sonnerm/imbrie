import imbrie.QRS5R
import imbrie.QRS5VStmt

/-! # QRS5VPassL · W3 of `QRS5V_workorder.md`: `PassL` at `F3` (at `F3g`)

Route A: at `F3`/`F3g` the schedule is nondecreasing, so `Kz = KzO ovRec` (`QRS5R.Kz_eq_KzO_ovRec`) and
`PassL` is `QRS5R.PassLR`, proved by `QRS5R.passLR_F3g` (which use `PairIn.span0` and the
proved `RecSpanL2`). The hypothesis `RecSpanL` (now `3 a_{k+2}`, i.e. `RecSpanL2`) is not needed. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open ImbrieModel

namespace QRS5V

open QPRun QPT1Price QPRLK
open QUGCeZone

variable {L : ℕ}

/-- `PassL` is `PassLR` on a nondecreasing schedule (`Kz = KzO ovRec`). -/
theorem w3_passL_of_passLR {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
    {y : coords e → ℝ} (hmono : ∀ k, aR F γ e y k ≤ aR F γ e y (k + 1))
    (h : QRS5R.PassLR F par' γ L e r y) : PassL F par' γ L e r y := by
  intro k hk
  rw [QRS5R.Kz_eq_KzO_ovRec F γ e par' L r y hmono, QRS5R.Kz_eq_KzO_ovRec F γ e par' L r y hmono]
  exact h k hk

theorem passL_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : QXFinal3.Par)
    {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    {n : ℕ} {r : RowKey''} (hne : (rowBase'' (QXFinal3.F3g Crec P q) par' γ L e n r).Nonempty)
    {y : coords e → ℝ} (hy : y ∈ Dr'' (QXFinal3.F3g Crec P q) par' γ L e n r)
    (S : QRS5S.PairIn (QXFinal3.F3g Crec P q) par' γ L e r.1 y) :
    QRS5V.PassL (QXFinal3.F3g Crec P q) par' γ L e r.1 y :=
  w3_passL_of_passLR
    (fun k => by
      show QPConstEx.aT k ≤ QPConstEx.aT (k + 1)
      have h := (QPConstEx.aT_ratio_nat k).1
      omega)
    (QRS5R.passLR_F3g P q hγ hne hy S)

end QRS5V
