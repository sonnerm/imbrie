import imbrie.QAEncoderDirect

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.RS
namespace QAAligned

def picks (L : ℕ) (e : CD.Key) (H : I1Hist.Hist) (j : ℕ) : List QUO2aRun.Trip :=
  (I1OpRun.birthsAt H j).filter fun q => decide (¬ Disjoint (clip L q.2.2) (inner L e (j+1)))

def guarded (ρ : QPFRow.FormalRow) (e : CD.Key) (x : ρ.κ → ℝ) : Prop :=
  ∀ j < ρ.clock, QCIso.IsoAt (QPFRow.W ρ x).P (QRD7.ZAG ρ x j) (picks ρ.L e ρ.hist j)

end QAAligned
