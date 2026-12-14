import imbrie.QAGaugeWindowGenerate
import imbrie.QAGaugeWindowMotion
import imbrie.QAGaugeWindowSplit

/-! # The frozen pass from one residual estimate and paired motions -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QAGauge
variable {L : ℕ} {κ : Type}

def SoftData (T : QUNv.TwoRun L) (j : ℕ) (e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y)
    {N : ℕ} (ok : T.OK N) (hj : j < N) (V : Finset (Fin L)) (W W' ε r' : ℝ)
    (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) : Prop :=
  ∃ δ θ Γ : ℝ,
    0 ≤ δ ∧ WordRates (W+δ) W' ε r' Γ θ ∧ splitFees T j V δ ε r' S φ dv ∧
    smallResidual T j e V (W+δ) ε r' T.W.P.Γ S φ dv ∧
    MotionTest (QUNv.TwoRun.ctx ok j hj e) (T.πA j) (T.πB j) V (W+δ) ε r' θ Γ S φ dv

end QAGauge
