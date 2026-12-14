import imbrie.QAGaugePinchRun
import imbrie.QAGaugeGuardRun
import imbrie.QAGaugeZoneRun

/-! # Verifying the hypotheses for compressed propagation along a row -/

set_option autoImplicit false
noncomputable section
open PX
namespace QAGauge.Track

variable {ρ : QPFRow.FormalRow} {x y : ρ.κ → ℝ} {G : Finset (Fin ρ.L)} {K V : ℕ → Finset (Fin ρ.L)}
  {o : QPBXTCCertP.OwnW}

theorem narrow_pass (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L)
    (hx : QRD7.LocRunHypG ρ x) (hy : QRD7.LocRunHypG ρ y)
    (hR : QFInrRegDef.RowRegII ρ y ρ.clock)
    (hz : ZoneGeometry ρ y (QFEgNeed.baseFr (QRRA.routeAC ρ) x) (QUO2aRun.modeOf ρ.tst) K V)
    {j : ℕ} (hj : j < ρ.clock) :
    Narrow (QPFRow.W ρ y).P (FC.wPassC ρ.par' (QPFRow.W ρ y) (frozenAt ρ x y (QUO2aRun.modeOf ρ.tst) j))
      (I1OpRun.birthsAt ρ.hist j) (V j) := by
  have hp := frozen_zone_pass hD hx hy hR hz hj (frozen_zone hD hx hy hR hz hj.le)
  refine ⟨hp.inv,hz.asg j hj,?_,(QRRA.hermSt_wRunR_any (QPS3.herm_start ρ y) j).2⟩
  refine Original.pass (original_run _ _ _ _ ?_) (splitNear_of_zone hp (Finset.Subset.refl _))
  intro k hk
  have hmono : ∀ m < ρ.clock, k ≤ m → V m ⊆ V k := by
    intro m hm hkm
    induction m, hkm using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ m _ ih =>
      have hm' : m < ρ.clock := Nat.lt_of_succ_lt hm
      exact (hz.pass _ hm).sub.trans ((hz.step m hm').trans ((QUSv.zoneStep_sub _ _).trans (ih hm')))
  have hk' := hk.trans hj
  exact splitNear_of_zone (frozen_zone_pass hD hx hy hR hz hk' (frozen_zone hD hx hy hR hz hk'.le))
    (hmono j hj hk.le)

theorem extra (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L)
    (hx : QRD7.LocRunHypG ρ x) (hy : QRD7.LocRunHypG ρ y)
    (hR : ∀ z, QFInrRegDef.RowRegII ρ z ρ.clock)
    (hz : ∀ z, ZoneGeometry ρ z (QFEgNeed.baseFr (QRRA.routeAC ρ) x) (QUO2aRun.modeOf ρ.tst) K V) :
    Extra (pair ρ x y) ρ.clock (roster ρ x y V G o) G V := by
  refine ⟨fun j hj => narrow_pass hD hx hx (hR x) (hz x) hj,
    fun j hj => narrow_pass hD hx hy (hR y) (hz y) hj,?_,fun _ _ _ h => ⟨h.2.1,h.1⟩⟩
  intro j hj τ
  let p := QFEgNeed.baseFr (QRRA.routeAC ρ) x
  let cn := QUO2aRun.modeOf ρ.tst
  let T := pair ρ x y
  have hg := row_stepGeo (hR x) hx (QUO2aRun.frzProv p) cn hj
  have ht : ∀ σ : I1OpStep.TIx ρ.L (T.bs j),
      MFI.SupportedOn ((I1OpStep.sPart ρ.L (T.reg j)).cell (I1OpStep.sCell (T.reg j) (T.bs j) σ)) (T.tA j σ.1).val := by
    have hr : T.reg j = QRD7.RgG ρ x j := run_reg_indep ρ _ _ _ _ j
    rw [hr]
    exact base_rot_supp hD hx hj
  exact localRotation hg.reg hg.cell (base_controlled hD hx hj) ht _ _ τ

end QAGauge.Track
