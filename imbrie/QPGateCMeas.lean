import imbrie.QPGateL
import imbrie.QPMR2
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPMR
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode

/-! # QPGateCMeas · route (C): measurability of `D_c^{gap}` (`QPGateL.MeasGap`)

Round of 2026-12-08. Log: `QP_GATEC_log.md`. New file; no existing file edited.

`D_c^{gap} = D_c ∩ GapClause`. `D_c` is `QPMR2.measurableSet_dom`. The gap clause is a finite intersection,
over the pivots `p` of the class, of `GapOK` at the state after the completed pass of clock `p.k` of the class's
formal run. Route (as `QPMR2` for `D_c`, `QPMR.runMeasT_of_pieces` for Type I's `testsSet`):

* the Type II sample is the Type I local sample of `extB e x` (`QPMR2.ofBox_extB`), the class run is `runH`
  (`QPMR2.frun_ofSample`), and the post-pass states are piecewise presented (`QPMR2.runH_wpm` + `QPMR.pass_pm`);
* on a piece, `GapOK` is measurable (`gapOK_pres`: `QPMRGapOK.gapOK` without the box clause; the core is
  `QUGaugeMeas.measurableSet_gap` on the Borel birth matrix and the Borel `g_B`).

Result: **`measGap`**, `MeasGap T F γ L e c` for every class under `∀ L, DBorel (F.D L)`, `ParBorel T.fp`,
`T.ϑ = T.fp.ϑ`; **`measGap_F3`**: at `F3 P qStar`, `T3 P qStar` with no hypothesis. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def QPT1Price
  QPRLT1 QPMR QPT2Cat QPMR2

namespace QPGateC

/-- **`GapOK` is measurable on a piece with a presentation** (`QPMRGapOK.gapOK` without the box clause). -/
theorem gapOK_pres (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (hB : BirthOpStmt L) (T : Set (coords e → ℝ)) (Z : (coords e → ℝ) → GState L)
    (p : Pres T Z) (q : PP.Iv × PP.Iv × PP.Iv) :
    MeasurableSet {x : T | I1WAgree.GapOK (WT F par' γ (ofBox e x)) (ofBox e x) 0 (Z x) q} := by
  have hk : ∀ x : T, (Z x).st.k = p.Y₀.st.k := fun x => (p.e x).k_eq
  have hK : QUGaugeBorel.EMeas fun x : T => birthOp (F.Pr γ (ofBox e x)) (Z x) q.1 q.2.1 :=
    hB (QPMRFinal.pieces F par' γ).tsum T Z (F.P γ) (fun x => F.Pr γ (ofBox e x)) (QPMR.rqVar_Pr F γ _) p q.1 q.2.1
  have hg : Measurable fun x : T => I1WRun.gB (WT F par' γ (ofBox e x)) (ofBox e x) 0 L
      p.Y₀.st.k q.2.2 := by
    have h : (fun x : T => I1WRun.gB (WT F par' γ (ofBox e x)) (ofBox e x) 0 L
        p.Y₀.st.k q.2.2) = fun x : T =>
        PX.RP.rad (ofBox e x) (I1WRun.boxS F.bp (F.P γ) 0 L p.Y₀.st.k q.2.2) *
          (F.P γ).ε ^ (F.bp.κB * (F.P γ).a p.Y₀.st.k) / 2 := rfl
    rw [h]
    exact (((QUGaugeMeas.measurable_rad_ofBox e _).comp measurable_subtype_coe).mul
      measurable_const).div_const _
  have key := QUGaugeMeas.measurableSet_gap hK hg (clip L q.2.1) (clip L q.2.2)
  convert key using 1
  ext x
  have hb : I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L p.Y₀.st.k q.2.2 =
      I1WRun.boxS F.bp (F.P γ) 0 L p.Y₀.st.k q.2.2 := rfl
  simp only [Set.mem_ofPred_eq, I1WAgree.GapOK, hk x]
  rfl

/-- **`GapOK` at the state after the completed pass of clock `k` of `runH`, at a birth `q`, is measurable**
(read piecewise on the post-pass states of `runH`). -/
theorem measurableSet_gapAt (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (hPar : ParBorel par') (hD : DBorel (F.D L)) (c : T2Class) (k : ℕ) (q : PP.Iv × PP.Iv × PP.Iv) :
    MeasurableSet {y : coords e → ℝ | I1WAgree.GapOK (WT F par' γ (ofBox e y)) (ofBox e y) 0
        (FC.wPassC par' (WT F par' γ (ofBox e y)) (runH F par' γ L e (rowOf c) c.hist y k)) q} := by
  have hP := QPMRFinal.pieces F par' γ
  have hpm : PMOn (Set.univ : Set (coords e → ℝ)) fun y =>
      FC.wPassC par' (WT F par' γ (ofBox e y)) (runH F par' γ L e (rowOf c) c.hist y k) :=
    (runH_wpm F par' γ L e hP hPar hD (rowOf c) c.hist k).bind fun T hTm _ ⟨w⟩ =>
      pass_pm F par' γ e hP.tsum hP.pv hPar (hP.cpass L) (hP.primD L e) (hP.primA L e) T _ hTm w
  have : MeasurableSet (Set.univ ∩ {y : coords e → ℝ | I1WAgree.GapOK (WT F par' γ (ofBox e y)) (ofBox e y) 0
        (FC.wPassC par' (WT F par' γ (ofBox e y)) (runH F par' γ L e (rowOf c) c.hist y k)) q}) :=
    hpm.measurableSet fun T hTm _ ⟨pr⟩ =>
      measurableSet_inter_of_subtype hTm (gapOK_pres F par' γ L e (hP.birthOp L) T _ pr q)
  simpa using this

/-- **The gap clause on the collared-box inputs is measurable** (finite intersection over the pivots; each
term is read piecewise on the post-pass states of `runH`). -/
theorem measurableSet_gapH (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (hPar : ParBorel par') (hD : DBorel (F.D L)) (c : T2Class) :
    MeasurableSet {y : coords e → ℝ | ∀ p ∈ c.piv,
      I1WAgree.GapOK (WT F par' γ (ofBox e y)) (ofBox e y) 0
        (FC.wPassC par' (WT F par' γ (ofBox e y)) (runH F par' γ L e (rowOf c) c.hist y p.k))
        (p.C, p.B, p.S)} := by
  have e1 : {y : coords e → ℝ | ∀ p ∈ c.piv,
      I1WAgree.GapOK (WT F par' γ (ofBox e y)) (ofBox e y) 0
        (FC.wPassC par' (WT F par' γ (ofBox e y)) (runH F par' γ L e (rowOf c) c.hist y p.k))
        (p.C, p.B, p.S)} =
      ⋂ p ∈ c.piv, {y | I1WAgree.GapOK (WT F par' γ (ofBox e y)) (ofBox e y) 0
        (FC.wPassC par' (WT F par' γ (ofBox e y)) (runH F par' γ L e (rowOf c) c.hist y p.k))
        (p.C, p.B, p.S)} := by
    ext y; simp
  rw [e1]
  exact MeasurableSet.biInter (List.finite_toSet _).countable fun p _ =>
    measurableSet_gapAt F par' γ L e hPar hD c p.k (p.C, p.B, p.S)

/-- **The in-`Q` birth clause of `GapClause` is measurable** (countable intersection over the clocks and the
births of the class history; the box test is a constant proposition). -/
theorem measurableSet_gapBirths (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (hPar : ParBorel par') (hD : DBorel (F.D L)) (c : T2Class) :
    MeasurableSet {y : coords e → ℝ | ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k,
      QUBxRowsRef.bbox F γ L k q.2.2 ⊆ Qu e →
      I1WAgree.GapOK (WT F par' γ (ofBox e y)) (ofBox e y) 0
        (FC.wPassC par' (WT F par' γ (ofBox e y)) (runH F par' γ L e (rowOf c) c.hist y k)) q} := by
  have e1 : {y : coords e → ℝ | ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k,
      QUBxRowsRef.bbox F γ L k q.2.2 ⊆ Qu e →
      I1WAgree.GapOK (WT F par' γ (ofBox e y)) (ofBox e y) 0
        (FC.wPassC par' (WT F par' γ (ofBox e y)) (runH F par' γ L e (rowOf c) c.hist y k)) q} =
      ⋂ k, ⋂ q ∈ I1OpRun.birthsAt c.hist k,
        {y | QUBxRowsRef.bbox F γ L k q.2.2 ⊆ Qu e →
          I1WAgree.GapOK (WT F par' γ (ofBox e y)) (ofBox e y) 0
            (FC.wPassC par' (WT F par' γ (ofBox e y)) (runH F par' γ L e (rowOf c) c.hist y k)) q} := by
    ext y; simp
  rw [e1]
  refine MeasurableSet.iInter fun k => MeasurableSet.biInter (List.finite_toSet _).countable fun q _ => ?_
  by_cases hb : QUBxRowsRef.bbox F γ L k q.2.2 ⊆ Qu e
  · simpa [hb] using measurableSet_gapAt F par' γ L e hPar hD c k q
  · simp [hb]

/-- **`MeasGap`**: `D_c^{gap}` is Borel in the local input, for every class, under the hypotheses of
`QPMR2.meas_dom_row`. -/
theorem measGap (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class)
    (hD : DBorel (F.D L)) (hPar : ParBorel T.fp) (hϑ : T.ϑ = T.fp.ϑ) :
    QPGateL.MeasGap T F γ L e c := by
  have hG := measurableSet_gapH F T.fp γ L e hPar hD c
  have e2 : QPGateL.domRGap T F γ L e c =
      {x : crd (QuC e) → ℝ | ofSample (QuC e) x ∈ Dom T F γ L (Qu e) c} ∩
        extB e ⁻¹' ({y : coords e → ℝ | ∀ p ∈ c.piv,
          I1WAgree.GapOK (WT F T.fp γ (ofBox e y)) (ofBox e y) 0
            (FC.wPassC T.fp (WT F T.fp γ (ofBox e y)) (runH F T.fp γ L e (rowOf c) c.hist y p.k))
            (p.C, p.B, p.S)} ∩
          {y : coords e → ℝ | ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k,
            QUBxRowsRef.bbox F γ L k q.2.2 ⊆ Qu e →
            I1WAgree.GapOK (WT F T.fp γ (ofBox e y)) (ofBox e y) 0
              (FC.wPassC T.fp (WT F T.fp γ (ofBox e y)) (runH F T.fp γ L e (rowOf c) c.hist y k)) q}) := by
    ext x
    simp only [QPGateL.domRGap, QPGateL.DomGap, QPGateL.GapClause, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_preimage]
    rw [QPGateL.wpar_eq hϑ, frun_ofSample T hϑ, ← ofBox_extB]
  unfold QPGateL.MeasGap
  rw [e2]
  exact (measurableSet_dom T F γ L e c hD hPar hϑ).inter
    (measurable_extB e (hG.inter (measurableSet_gapBirths F T.fp γ L e hPar hD c)))

/-- **`MeasGap` at `F3 P qStar`, `T3 P qStar`**: no hypothesis (as `QPMR2.keptRowsDR_meas`). -/
theorem measGap_F3 (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) :
    QPGateL.MeasGap (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ L e c :=
  measGap _ _ γ L e c (dBorel_F3 P QUConst.qStar L) QPMRStar.parBorel_qStar rfl

end QPGateC

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPGateC
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem measGap_F3g (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) :
    QPGateL.MeasGap (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ L e c :=
  measGap _ _ γ L e c (dBorel_F3g (Crec := Crec) P QUConst.qStar L) QPMRStar.parBorel_qStar rfl

end QPGateC
