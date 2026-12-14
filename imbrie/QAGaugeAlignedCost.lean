import imbrie.QAGaugePinchRun

/-! # Contact costs at the first sample are independent of the frame comparison -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX
namespace QAAligned

variable {L : ℕ} {κ : Type}

def raw_cost (par : I1FRun.Params) (P : I1WRun.WPar) (w : I1WRun.WSt L) (bs : List QUO2aRun.Trip)
    (B : I1OpStep.TIx L bs → Prop) (G : Finset (Fin L))
    (Wc ε us : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) : ℝ :=
  let Z := FC.wPassC par P w
  let R := QUP3.regAt P bs w
  let g := QUO2aRun.stepDataT P.P Z R bs (fun _ => 1)
  ∑ τ, if B τ then
    (∑ i ∈ QAGauge.assignedTo g τ, QAGauge.Track.contact G Z (QAGauge.Track.incoming Z Wc ε us S φ dv) i) +
      ∑ q ∈ QFEcFrz.stockC P.P Z R bs (fun _ => 1) τ, QAGauge.Track.waiting Z Wc ε us S φ dv q
    else 0

theorem cost_eq_raw (T : QUNv.TwoRun L) (B : QAGauge.Track.Chosen T) (G : Finset (Fin L))
    (Wc ε us : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (j : ℕ) :
    QAGauge.Track.contactCost T B G Wc ε us S φ dv j =
      raw_cost T.par T.W (T.rA j) (T.bs j) (B j) G Wc ε us S φ dv := rfl

end QAAligned
