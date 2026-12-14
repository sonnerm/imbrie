import imbrie.QAGaugeWindowPrepare

/-! # Short residual estimate within the post-pass box -/

set_option autoImplicit false
noncomputable section

namespace QAGauge

variable {L : ℕ} {κ : Type}

section At

variable (T : QUNv.TwoRun L) (j : ℕ)
  (e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y)

def smallResidual (V : Finset (Fin L)) (W ε r Γ : ℝ) (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) : Prop :=
  ∀ i : QULocNF.SelN T.W.P ((T.rA j).Y).st, ¬ QUNv.lF T.W.P (T.rA j).Y i.1 →
    residSet T.W.P (T.rA j).Y i ⊆ V →
    seedFits W ε r Γ S φ dv (QULocNF.RwN T.W.P ((T.rA j).Y).st (QUNv.lF T.W.P (T.rA j).Y) i.1)
      (((T.rA j).Y).st.ord.entry i.1).grade (((T.rA j).Y).st.ord.entry i.1).anchor
      (QULocNF.RN T.W.P ((T.rA j).Y).st (QUNv.lF T.W.P (T.rA j).Y) (T.πA j) i.1)
      (QULocNF.RN T.W'.P ((T.rB j).Y).st (QUNv.lF T.W'.P (T.rB j).Y) (T.πB j) (QUNear.eoU e i.1))

end At

end QAGauge
