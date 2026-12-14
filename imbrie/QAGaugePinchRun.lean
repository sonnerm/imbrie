import imbrie.QAGaugePinchStep
import imbrie.QAGaugePinchUnitary
import imbrie.QAGaugePinchZone
import imbrie.QAGaugeTrackRun

/-! # Summing the contact cost along a two-sample run -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL PX.RS
namespace QAGauge.Track

variable {L : ℕ} {κ : Type}

structure Extra (T : QUNv.TwoRun L) (N : ℕ) (B : Chosen T)
    (G : Finset (Fin L)) (V : ℕ → Finset (Fin L)) : Prop where
  left : ∀ j < N, Narrow T.W.P (T.zA j) (T.bs j) (V j)
  right : ∀ j < N, Narrow T.W'.P (T.zB j) (T.bs j) (V j)
  rot : ∀ j < N, ∀ τ : I1OpStep.TIx L (T.bs j),
    LocalRotation (clip L (I1OpStep.tB τ)) (clip L (I1VCompose.tS τ)) ((stepA T j).Tall : Op L)
  chosen : ∀ j < N, ∀ τ, B j τ → clip L (I1OpStep.tB τ) ⊆ G ∧ clip L (I1VCompose.tS τ) ⊆ V j

def contactCost (T : QUNv.TwoRun L) (B : Chosen T) (G : Finset (Fin L))
    (W ε us : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (j : ℕ) : ℝ :=
  ∑ τ, if B j τ then
    (∑ i ∈ assignedTo (stepA T j) τ, contact G (T.zA j) (incoming (T.zA j) W ε us S φ dv) i) +
      ∑ q ∈ QFEcFrz.stockC T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) τ, waiting (T.zA j) W ε us S φ dv q
    else 0

end QAGauge.Track
