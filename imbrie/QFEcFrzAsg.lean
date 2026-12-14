import imbrie.QFEcFrz
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QRS4CInv
import imbrie.QUNvRun
import imbrie.QUO2aRun
import imbrie.ext.imbrie_lla_closure.LowGradePending

/-! # QFEcFrzAsg · the assignment-budget leaf of the frozen engine at the canonical ledger is discharged

QA workflow, round four, track `engcore`, freeze call. Memo: `imbrie/QF_EC_freeze_r4.md`. New file. It imports
one file of `imbrie_lla_closure/` (`LowGradePending`, Astra's; compiled in this tree) and is kept apart from
`QFEcFrz.lean` so that the frozen statement has no import outside `imbrie/`.

At the canonical ledger the assignment budget of a clock is the finiteness of the assigned fibres
(`QFEcFrz.AsgFin`, `QFEcFrz.stepFacts_ledC`). Astra's `fibre_finite` gives it from `I1QPass.PendGF`
(`asgFin_of_pendGF`), and `pendGF_frozen` gives `PendGF` at every clock of the all-frozen pair of a Type I
row under `FC.LegalRunHyp` (`asgFin_frzTwo`). So at a Type I row the budget leaf is a theorem; what is left
of the step facts is `QFEcFrz.StepBase` (`stepFacts_frzTwo`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical
open Finset

namespace QFEcFrzAsg

open MBL Matrix ImbrieModel PX QUNv QPRun QPT1Price QUO2aRun QRS4C ImbrieClosure.LowGradePending

variable {L : ℕ}

/-- **The assigned fibres are finite under `PendGF`** (Astra's `fibre_finite`), for any two-run. -/
theorem asgFin_of_pendGF (T : TwoRun L) (j : ℕ) (hgf : I1QPass.PendGF (T.zA j).st) :
    QFEcFrz.AsgFin T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) :=
  fun τ => fibre_finite T j hgf τ

/-- **At the all-frozen pair of a Type I row the budget leaf holds at every clock** (legal run). -/
theorem asgFin_frzTwo {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
    {C θ β : ℝ} {K : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ β K)
    (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) (x y : coords e → ℝ) (j : ℕ) :
    QFEcFrz.AsgFin (frzTwo F par' γ L e r cn p x y).W.P ((frzTwo F par' γ L e r cn p x y).zA j)
      ((frzTwo F par' γ L e r cn p x y).reg j) ((frzTwo F par' γ L e r cn p x y).bs j)
      ((frzTwo F par' γ L e r cn p x y).tA j) :=
  asgFin_of_pendGF _ j (pendGF_frozen hL cn p x y j)

/-- **The step facts of a clock at the canonical ledger, at a Type I row: only the base facts are left.** -/
theorem stepFacts_frzTwo {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
    {C θ β : ℝ} {K : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ β K)
    (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) (x y : coords e → ℝ) (W ε us : ℝ)
    (S : Finset (coords e)) (φ : coords e → Fin L → ℝ) (j : ℕ)
    (hb : QFEcFrz.StepBase (frzTwo F par' γ L e r cn p x y) j) :
    QFEcFrz.StepFacts (frzTwo F par' γ L e r cn p x y) W ε us S φ
      (QFEcFrz.ledC (frzTwo F par' γ L e r cn p x y) W ε us φ) j :=
  QFEcFrz.stepFacts_ledC _ W ε us S φ j hb (asgFin_frzTwo hL cn p x y j)

end QFEcFrzAsg
