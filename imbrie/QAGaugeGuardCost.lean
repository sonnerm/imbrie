import imbrie.QAGaugeDepth
import imbrie.QAGaugeGuardRun
import imbrie.QAGaugePinchRun

/-! # Clock contact-cost input for selected births -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel
namespace QAGauge

variable {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
  {c : QPT2Cat.T2Class} {C : I1BRun.Consts} {dstar : ℝ}

def ClockInput (sp : ℕ → ℝ) (Pl : QPBXTCCert.Plan T F γ L e n c C dstar) (v : Fin c.rows.length)
    (o : QPBXTCCertP.OwnW) (W ε us : ℝ) (φ : QPT2Cat.crd (QPT2Cat.QuC e) → Fin L → ℝ)
    (βT : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ) : Prop :=
  let ρ := QFGeoHA.rowv T F γ sp L e c v
  let Pr := QPFRowRad.JointP (QPGateL.domRGap T F γ L e c) (Pl.d.pivot (Pl.d.group v))
  let S := QPDR.piv (Pl.d.pivot (Pl.d.group v))
  let G := insideS0 L c (c.rows.get v)
  ∀ x y, Pr x y →
    let t := Track.pair ρ x y
    let B := Track.roster ρ x y (afterZone L e) G o
    2 * (∑ j ∈ Finset.range ρ.clock, Track.contactCost t B G W ε us S φ (fun k => |x k - y k|) j) ≤
      QPDRA2.rho S βT x y

end QAGauge
