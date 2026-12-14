import imbrie.QFEcFrz
import imbrie.QFEgNeed

/-! # A direct pair on all admissible pivots -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.RS
namespace QAAligned

def pair (ρ : QPFRow.FormalRow) (x y : ρ.κ → ℝ) : QUNv.TwoRun ρ.L :=
  { QFEcFrz.two ρ (fun _ _ => false) (QFEgNeed.baseFr (QRRA.routeAC ρ) x) x y with
      R := QPFRow.ownG ρ x
      R1 := QPFRow.gaugeProvG ρ ρ.tst (QPFRowGen.pvAG ρ) x y }

def inner (L : ℕ) (e : CD.Key) (k : ℕ) :=
  QULd.inner L (QPT2Cat.Qu e) (QULk.dKg 0 (QULd.pF 4000) (QUGSep.gk QPConstEx.parT) QULq.gdB k)

def Covered (ρ : QPFRow.FormalRow) (e : CD.Key) : Prop :=
  ∀ j < ρ.clock, ∀ q ∈ I1OpRun.birthsAt ρ.hist j,
    ¬ Disjoint (clip ρ.L q.2.2) (inner ρ.L e (j+1)) → ρ.tst (j,q)

end QAAligned
