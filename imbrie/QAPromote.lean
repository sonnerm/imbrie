import imbrie.QARoster

/-! # Matching only the short ordinary records needed to bound promotions -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAExcess
variable {L : ℕ}

def DiagAt (par' : I1FRun.Params) (P : PX.Params) (s : I1WRun.WSt L) : Prop :=
  ∀ i, ((I1WTRun.compPrimT par' P s.F s.gt s.Y.st).gd i).IsDiag

theorem actual_diag (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (e : CD.Key) (r : QPT1Price.RowKey)
    (x y : QPT1Price.coords e → ℝ) (h : QUGCdRun.LocRunHyp F par' γ L e r (F.D L) y)
    (j : ℕ) (hj : j < QPT1Price.jOf F.par e) :
    ∀ i, (((QARoster.pair F par' γ L e r x y).πB j).gd i).IsDiag := by
  change DiagAt par' (QPT1Def.WT F par' γ (QPRLT1.ofBox e y)).P
    (QUO2aRun.runR F par' γ L e r (QUO2aRun.ownAt F γ L e y) (fun _ _ => false) y j)
  rw [QUO2aRun.runR_own]
  exact (h.clock j hj).diag

end QAExcess

