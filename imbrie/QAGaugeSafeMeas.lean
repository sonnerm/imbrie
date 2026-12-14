import imbrie.DStarPresentation
import imbrie.QAEncoderDirectDomain
import imbrie.QAGaugeSafe
import imbrie.QPFRow
import imbrie.QPFRowII
import imbrie.QPMR
import imbrie.QPMR2
import imbrie.QPRLT1
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef

/-! # Measurability of pending isolation on each formal class -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX QPRLT1 QPT2Cat QPMR QPMR2 QAAligned QPFRow
namespace QAGauge.BoxSafe

theorem meas_picks (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (hPar : ParBorel par') (hD : DBorel (F.D L)) (c : T2Class) (k : ℕ) :
    MeasurableSet {y : QPT1Price.coords e → ℝ | QCIso.IsoAt (F.Pr γ (ofBox e y))
        (FC.wPassC par' (QPT1Def.WT F par' γ (ofBox e y)) (runH F par' γ L e (rowOf c) c.hist y k))
        (picks L e c.hist k)} := by
  have hP := QPMRFinal.pieces F par' γ
  have hpm : PMOn (Set.univ : Set (QPT1Price.coords e → ℝ)) fun y =>
      FC.wPassC par' (QPT1Def.WT F par' γ (ofBox e y)) (runH F par' γ L e (rowOf c) c.hist y k) :=
    (runH_wpm F par' γ L e hP hPar hD (rowOf c) c.hist k).bind fun T hTm _ ⟨w⟩ =>
      pass_pm F par' γ e hP.tsum hP.pv hPar (hP.cpass L) (hP.primD L e) (hP.primA L e) T _ hTm w
  refine QPMR2.measurableSet_of_piecewise hpm fun T _ ⟨p⟩ => ?_
  exact DStarPresentation.measurable_isoAt_pres T _ p (fun x => F.Pr γ (ofBox e x)) (F.P γ).b
    (fun _ => rfl) (picks L e c.hist k)


variable {T : T2Par} {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {c : T2Class}

theorem meas_guarded (hD : DBorel (F.D L)) (hPar : ParBorel T.fp) (hϑ : T.ϑ = T.fp.ϑ) (r : KRow) :
    MeasurableSet {x : crd (QuC e) → ℝ | guarded (rowII T F γ L e c r) e x} := by
  have hset : {x : crd (QuC e) → ℝ | guarded (rowII T F γ L e c r) e x} =
      ⋂ k : ℕ, ⋂ _ : k < r.t,
        extB e ⁻¹' {y : QPT1Price.coords e → ℝ | QCIso.IsoAt (F.Pr γ (ofBox e y))
          (FC.wPassC T.fp (QPT1Def.WT F T.fp γ (ofBox e y)) (runH F T.fp γ L e (rowOf c) c.hist y k))
          (picks L e c.hist k)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, guarded]
    refine forall_congr' fun k => forall_congr' fun _ => ?_
    change QCIso.IsoAt (F.Pr γ (ofSample (QuC e) x)) (zG (rowII T F γ L e c r) x k) (picks L e c.hist k) ↔ _
    rw [QPGateL.zG_rowII_eq hϑ, QPGateL.wpar_eq hϑ, frun_ofSample T hϑ, ← ofBox_extB]
  rw [hset]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurable_extB e (meas_picks F T.fp γ L e hPar hD c k)

theorem meas (hD : DBorel (F.D L)) (hPar : ParBorel T.fp) (hϑ : T.ϑ = T.fp.ϑ) :
    MeasurableSet (dom T F γ L e c) := by
  refine MeasurableSet.inter (Box.meas (QPGateC.measGap T F γ L e c hD hPar hϑ)) ?_
  have hs : {x : crd (QuC e) → ℝ | ∀ r ∈ c.rows, guarded (rowII T F γ L e c r) e x} =
      ⋂ r ∈ c.rows, {x : crd (QuC e) → ℝ | guarded (rowII T F γ L e c r) e x} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hs]
  exact MeasurableSet.biInter (List.finite_toSet _).countable fun r _ => meas_guarded hD hPar hϑ r

theorem meas_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
    (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) :
    MeasurableSet (dom (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ L e c) :=
  meas (dBorel_F3g (Crec := Crec) P QUConst.qStar L) QPMRStar.parBorel_qStar rfl

end QAGauge.BoxSafe
