import imbrie.QAGaugeWeightFinal
import imbrie.QAShellPaid

/-! # Passing the anchored motion bound to the short-residual estimate -/

set_option autoImplicit false
noncomputable section
open scoped Classical NNReal

namespace QAGauge.Budget

variable {L N j : ℕ} {T : QUNv.TwoRun L} {B A V : ℕ → Finset (Fin L)} {κ : Type}
  {ρ : ℝ≥0} {ε : ℝ} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
  {e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y}

variable (h : Scope T N j B A V ρ ε S φ dv)
include h

theorem Scope.residual_of_anchors (ok : T.OK N) (hp : T.W.P.Valid)
    (heq : T.W'.P.Γ = T.W.P.Γ) (hn : NonnegWeights T.Y0)
    (hr : PairReady T j (B j) (V j))
    (hf : Running T j (B j) ε S φ dv (high ε) 157 e)
    (hl : ∃ e, Running T j (B j) ε S φ dv (low ε) 150 e)
    (hδ : QAShell.WidthsOn T j e (V j) ρ ε S φ dv)
    (ha : QAShell.Anchors (QUNv.TwoRun.ctx ok j h.tick e) (T.πA j) (T.πB j) (V j) (high ε j) S φ dv) :
    ResidualCost T j e (V j) (high ε (j+1)/4) ε 157 S φ dv := by
  refine h.residual ok hp heq hn hr hf hl hδ ?_
  intro x _ hv hc
  have hx := ha x hv hc
  unfold Triangle.anchorPrice at hx
  rw [show T.W.P.ε = ε from congrArg PX.Params.ε h.family] at hx
  exact hx

end QAGauge.Budget
