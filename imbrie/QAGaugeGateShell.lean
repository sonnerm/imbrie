import imbrie.QAGaugeGateCharge
import imbrie.QAGaugeWindowMass

/-! # The change of averaging gates at fixed operators

Evaluate both sampling kernels at the first state. The accepted
letters whose booking lies in the output box obey a common pair
of bounds, one for the pass and another for the residual.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator

namespace QAGauge.Triangle

variable {L : ℕ} {κ : Type}

def gateShift (T : QUNv.TwoRun L) (j : ℕ)
    (a : QULocNF.AccN T.W.P (T.rA j).Y.st (QUNv.lF T.W.P (T.rA j).Y)) : ℝ :=
  ‖I1WPrim.shellS T.W.P (I1WPrim.coreUnits (T.rB j).F (T.rB j).gt) (T.rA j).Y.st a.1.1 a.1.2 -
    I1WPrim.shellS T.W.P (I1WPrim.coreUnits (T.rA j).F (T.rA j).gt) (T.rA j).Y.st a.1.1 a.1.2‖

structure GateShift (T : QUNv.TwoRun L) (j : ℕ) (V : Finset (Fin L)) (δ : ℝ) (Wa : ℕ → ℝ)
    (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) : Prop where
  profile : ∀ a, (T.rA j).Y.st.part.phys (QULocNF.tbN T.W.P (T.rA j).Y.st (QUNv.lF T.W.P (T.rA j).Y) a) ⊆ V →
    gateShift T j a ≤ 1/4 * profilePrice T.W.P (T.rA j).Y δ S φ dv a
  anchored : ∀ a, (T.rA j).Y.st.part.phys (QULocNF.tbN T.W.P (T.rA j).Y.st (QUNv.lF T.W.P (T.rA j).Y) a) ⊆ V →
    ¬ PX.Weak.Crowded T.W.P (T.rA j).Y.st a.1.1 →
    let Y := (T.rA j).Y
    let i := a.1.1
    gateShift T j a ≤ 1/4 * allowance T.W.P Y T.W.P.ε
      (anchorPrice T.W.P Y (Wa (Y.st.ord.entry i).grade) S φ dv i) a.1.2

end QAGauge.Triangle
