import imbrie.QAAlignedPlan
import imbrie.QAGaugeDomain
import imbrie.QAWideStart

/-! # Bare record cost for a paired row -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel
namespace QAAligned

variable {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : QPT2Cat.T2Class}
    {C : I1BRun.Consts} {dstar : ℝ}

variable {G : QPBXTCCertP.DRGeoP} {Pl : QPBXTCCert.Plan T F γ L e n c C dstar} {v : Fin c.rows.length}
  {o : QPBXTCCertP.OwnW} {x y : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ}

theorem low_input (hP : QPBXTCCertP.AdmP G Pl) (hD : G.dist = fun c h k => QPGeoFz.distK c h k / 512)
    (ho : QPBXTCCertP.OwnAt G Pl v o) (hc : QAGauge.Track.CoreOK F γ c (c.rows.get v) o)
    (hxy : QPFRowRad.JointP (QAGauge.Box.dom T F γ L e c) (Pl.d.pivot (Pl.d.group v)) x y) :
    let ρ := QPFRow.rowII T F γ L e c (c.rows.get v)
    let t := pair ρ x y
    ∀ E : I1RLDefs.LocIso (QUNear.UL L) (t.rA 0).Y (t.rB 0).Y,
      (marks ρ x y (QAGauge.insideS0 L c (c.rows.get v)) o x y).total E ≤
        QPDRA2.rho (QPDR.piv (Pl.d.pivot (Pl.d.group v))) (fun k => QAGauge.lowCost (Pl.kind v k)) x y / 2 := by
  intro ρ t E
  apply (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).2
  exact QAWide.start_cost hP hD ho hc ⟨hxy.1.1,hxy.2.1.1,hxy.2.2⟩ E
    (QFEgLd.bareUniq_runG ρ t.R t.cn x 0)
    (QFEgLd.bareOK_runG ρ t.R t.cn x 0) (QFEgLd.bareOK_runG ρ t.R1 t.cn y 0)

end QAAligned
