import imbrie.QAExcessRun
import imbrie.QAExcessPass

/-! # Promotion and pending charges in the interval influencing the final energy difference -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator

namespace QAProtected
variable {L : ℕ} (T : QUNv.TwoRun L)

def localAmount (j : ℕ) (V : Finset (Fin L))
    (E : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y) : ℝ :=
  ∑ i : QAExcess.Short T.W.P (T.rA j).Y,
    if (T.rA j).Y.st.part.phys ((T.rA j).Y.st.ord.entry i.1).book ⊆ V
    then ‖(T.πB j).gd (QUNear.eoU E i.1) - (T.πA j).gd i.1‖ else 0

def LocalMatches (j : ℕ) (V : Finset (Fin L)) (m : ℝ) : Prop :=
  ∃ E : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y, localAmount T j V E ≤ m

def localBill (Ψ : QAExcess.Frames T) (j : ℕ) (U : Finset (Fin L)) : ℝ :=
  ∑ τ : I1OpStep.TIx L (T.bs j), if (PX.RS.clip L (I1VCompose.tS τ) ∩ U).Nonempty then
    QAExcess.pendPrice (P := T.W.P) (P' := T.W'.P) (Z := T.zA j) (Z' := T.zB j)
      (T.reg j) (T.bs j) (T.tA j) (T.tB j) (Ψ j) τ else 0

end QAProtected
