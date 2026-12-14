import imbrie.QPS8Run
import imbrie.QPGateCMeas
import imbrie.QPGhERun
import imbrie.QPMR
import imbrie.QPMR2
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPFRowRing

/-! # QPS8Dom · S8: measurability of `domF` (the filtered class domain), at `zeroBad` and at F3

Round of 2026-12-08. Log: `QP_S8_log.md`. New file; no existing file edited.

**The statement** (the open item of `QP_S6EBR_log.md` §3): for the ghost-free class filter family `zeroClsF`,
`QPGhE.domF T F γ L e c (zeroClsF T F γ)` is Borel in the local input on `crd (QuC e)`.

Route (as `QPGateC.measGap`): `frunF` at the local input `x` is the box-coordinate run `QPS8.runHF` at `extB e x`
(`frunF_eq_runHF`, by `ofBox_extB`), piecewise presented (`QPS8.runHF_wpm`); the gate clause is `measurableSet_gt`;
the gap clause reads `GapOK` at the zeroed pass state, which is presented on each piece (`presZeroBad`, then
`QPGateC.gapOK_pres`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPFRowRing QPMR QPT1Def QPT1Price QPRLT1 QPT2Cat QPMR2

namespace QPS8

section Dom
variable (T : T2Par) (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class)

/-- **The filtered class run at the local input is the box-coordinate filtered run at `extB e x`.** -/
theorem frunF_eq_runHF (x : crd (QuC e) → ℝ) (k : ℕ) :
    QPGhE.frunF T F γ L e c (QPGhE.zeroClsF T F γ) x k =
      runHF F T.fp γ L e (rowOf c) c.hist (QPGhE.tstCls c) (extB e x) k := by
  unfold QPGhE.frunF QPGhE.Wc runHF
  rw [ofBox_extB]
  rfl

/-- **The filtered pass state at the local input** (`zF` at the ghost-free filter) is the zeroed completed pass
of the box-coordinate run. -/
theorem zF_eq (x : crd (QuC e) → ℝ) (k : ℕ) :
    QPGhE.zF T F γ L e c (QPGhE.zeroClsF T F γ) x k =
      zeroBad (F.Pr γ (ofBox e (extB e x))) (QPGhE.tstCls c k)
        (FC.wPassC T.fp (WT F T.fp γ (ofBox e (extB e x)))
          (runHF F T.fp γ L e (rowOf c) c.hist (QPGhE.tstCls c) (extB e x) k)) := by
  rw [← frunF_eq_runHF T F γ L e c x k]
  unfold QPGhE.zF QPGhE.Wc QPGhE.zeroClsF QPGhE.zeroCls
  rw [ofBox_extB]
  rfl

/-- The gate clause of the pivot `p`, in box coordinates. -/
def gateSetH (p : FH.BirthRec) : Set (coords e → ℝ) :=
  {y | ((runHF F T.fp γ L e (rowOf c) c.hist (QPGhE.tstCls c) y (p.k + 1)).gt p.B).1 = 1}

/-- The gap clause of the pivot `p`, in box coordinates (`GapOK` at the zeroed pass state of clock `p.k`). -/
def gapSetH (p : FH.BirthRec) : Set (coords e → ℝ) :=
  {y | I1WAgree.GapOK (WT F T.fp γ (ofBox e y)) (ofBox e y) 0
    (zeroBad (F.Pr γ (ofBox e y)) (QPGhE.tstCls c p.k)
      (FC.wPassC T.fp (WT F T.fp γ (ofBox e y))
        (runHF F T.fp γ L e (rowOf c) c.hist (QPGhE.tstCls c) y p.k)))
    (p.C, p.B, p.S)}

theorem measurableSet_gateH (hD : DBorel (F.D L)) (hPar : ParBorel T.fp) (p : FH.BirthRec) :
    MeasurableSet (gateSetH T F γ L e c p) :=
  measurableSet_gt (runHF_wpm F T.fp γ L e (QPMRFinal.pieces F T.fp γ) hPar hD (rowOf c) c.hist
    (QPGhE.tstCls c) (p.k + 1)) p.B

theorem measurableSet_gapAtH (hD : DBorel (F.D L)) (hPar : ParBorel T.fp) (k : ℕ)
    (q : PP.Iv × PP.Iv × PP.Iv) :
    MeasurableSet {y : coords e → ℝ | I1WAgree.GapOK (WT F T.fp γ (ofBox e y)) (ofBox e y) 0
      (zeroBad (F.Pr γ (ofBox e y)) (QPGhE.tstCls c k)
        (FC.wPassC T.fp (WT F T.fp γ (ofBox e y))
          (runHF F T.fp γ L e (rowOf c) c.hist (QPGhE.tstCls c) y k))) q} := by
  have hP := QPMRFinal.pieces F T.fp γ
  have hpm : PMOn (Set.univ : Set (coords e → ℝ)) fun y =>
      FC.wPassC T.fp (WT F T.fp γ (ofBox e y))
        (runHF F T.fp γ L e (rowOf c) c.hist (QPGhE.tstCls c) y k) :=
    (runHF_wpm F T.fp γ L e hP hPar hD (rowOf c) c.hist (QPGhE.tstCls c) k).bind
      fun S hSm _ ⟨w⟩ =>
        pass_pm F T.fp γ e hP.tsum hP.pv hPar (hP.cpass L) (hP.primD L e) (hP.primA L e) S _ hSm w
  have key : ∀ S : Set (coords e → ℝ), MeasurableSet S →
      Pres S (fun y => FC.wPassC T.fp (WT F T.fp γ (ofBox e y))
        (runHF F T.fp γ L e (rowOf c) c.hist (QPGhE.tstCls c) y k)) →
      MeasurableSet (S ∩ {y : coords e → ℝ | I1WAgree.GapOK (WT F T.fp γ (ofBox e y)) (ofBox e y) 0
      (zeroBad (F.Pr γ (ofBox e y)) (QPGhE.tstCls c k)
        (FC.wPassC T.fp (WT F T.fp γ (ofBox e y))
          (runHF F T.fp γ L e (rowOf c) c.hist (QPGhE.tstCls c) y k))) q}) := by
    intro S hSm pr
    have pr' : Pres S (fun y => zeroBad (F.Pr γ (ofBox e y)) (QPGhE.tstCls c k)
        (FC.wPassC T.fp (WT F T.fp γ (ofBox e y))
          (runHF F T.fp γ L e (rowOf c) c.hist (QPGhE.tstCls c) y k))) :=
      (presZeroBad pr (F.P γ) (QPGhE.tstCls c k)).congr fun x =>
        (zeroBad_congr_b (P := F.P γ) (P' := F.Pr γ (ofBox e x)) rfl _ _).symm
    have h1 := QPGateC.gapOK_pres F T.fp γ L e (hP.birthOp L) S _ pr' q
    exact measurableSet_inter_of_subtype hSm h1
  have := hpm.measurableSet (A := {y : coords e → ℝ | I1WAgree.GapOK (WT F T.fp γ (ofBox e y)) (ofBox e y) 0
      (zeroBad (F.Pr γ (ofBox e y)) (QPGhE.tstCls c k)
        (FC.wPassC T.fp (WT F T.fp γ (ofBox e y))
          (runHF F T.fp γ L e (rowOf c) c.hist (QPGhE.tstCls c) y k))) q}) fun S hSm _ ⟨pr⟩ => key S hSm pr
  simpa using this

theorem measurableSet_gapH (hD : DBorel (F.D L)) (hPar : ParBorel T.fp) (p : FH.BirthRec) :
    MeasurableSet (gapSetH T F γ L e c p) :=
  measurableSet_gapAtH T F γ L e c hD hPar p.k (p.C, p.B, p.S)

/-- **The in-`Q` birth clause of `domF`, in box coordinates**, is Borel. -/
theorem measurableSet_birthsH (hD : DBorel (F.D L)) (hPar : ParBorel T.fp) :
    MeasurableSet {y : coords e → ℝ | ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k,
      QUBxRowsRef.bbox F γ L k q.2.2 ⊆ Qu e →
      I1WAgree.GapOK (WT F T.fp γ (ofBox e y)) (ofBox e y) 0
        (zeroBad (F.Pr γ (ofBox e y)) (QPGhE.tstCls c k)
          (FC.wPassC T.fp (WT F T.fp γ (ofBox e y))
            (runHF F T.fp γ L e (rowOf c) c.hist (QPGhE.tstCls c) y k))) q} := by
  have e1 : {y : coords e → ℝ | ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k,
      QUBxRowsRef.bbox F γ L k q.2.2 ⊆ Qu e →
      I1WAgree.GapOK (WT F T.fp γ (ofBox e y)) (ofBox e y) 0
        (zeroBad (F.Pr γ (ofBox e y)) (QPGhE.tstCls c k)
          (FC.wPassC T.fp (WT F T.fp γ (ofBox e y))
            (runHF F T.fp γ L e (rowOf c) c.hist (QPGhE.tstCls c) y k))) q} =
      ⋂ k, ⋂ q ∈ I1OpRun.birthsAt c.hist k, {y : coords e → ℝ | QUBxRowsRef.bbox F γ L k q.2.2 ⊆ Qu e →
      I1WAgree.GapOK (WT F T.fp γ (ofBox e y)) (ofBox e y) 0
        (zeroBad (F.Pr γ (ofBox e y)) (QPGhE.tstCls c k)
          (FC.wPassC T.fp (WT F T.fp γ (ofBox e y))
            (runHF F T.fp γ L e (rowOf c) c.hist (QPGhE.tstCls c) y k))) q} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [e1]
  refine MeasurableSet.iInter fun k => MeasurableSet.biInter (List.finite_toSet _).countable fun q _ => ?_
  by_cases hb : QUBxRowsRef.bbox F γ L k q.2.2 ⊆ Qu e
  · simpa only [hb, forall_const] using measurableSet_gapAtH T F γ L e c hD hPar k q
  · simp only [hb, false_implies, Set.ofPred_true, MeasurableSet.univ]

/-- **The box-coordinate form of the pivot clauses of `domF`** is Borel. -/
theorem measurableSet_pivH (hD : DBorel (F.D L)) (hPar : ParBorel T.fp) :
    MeasurableSet {y : coords e → ℝ | ∀ p ∈ c.piv,
      y ∈ gateSetH T F γ L e c p ∧ y ∈ gapSetH T F γ L e c p} := by
  have e1 : {y : coords e → ℝ | ∀ p ∈ c.piv,
      y ∈ gateSetH T F γ L e c p ∧ y ∈ gapSetH T F γ L e c p} =
      ⋂ p ∈ c.piv, (gateSetH T F γ L e c p ∩ gapSetH T F γ L e c p) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
  rw [e1]
  exact MeasurableSet.biInter (List.finite_toSet _).countable fun p _ =>
    (measurableSet_gateH T F γ L e c hD hPar p).inter (measurableSet_gapH T F γ L e c hD hPar p)


/-- **`MeasF` at `zeroBad`**: the filtered class domain of the ghost-free class filter family is Borel in the
local input, for every class, under the hypotheses of `QPMR2.meas_dom_row` (no `T.ϑ = T.fp.ϑ`: `domF` reads
the run through `Wc`, which is `WT F T.fp`). -/
theorem measurableSet_domF_zero (hD : DBorel (F.D L)) (hPar : ParBorel T.fp) :
    MeasurableSet (QPGhE.domF T F γ L e c (QPGhE.zeroClsF T F γ)) := by
  have hG := measurableSet_pivH T F γ L e c hD hPar
  have hU : MeasurableSet {x : crd (QuC e) → ℝ | ∀ z ∈ Qu e, QPCyl.BlockUnit (ofSample (QuC e) x) z} := by
    have : {x : crd (QuC e) → ℝ | ∀ z ∈ Qu e, QPCyl.BlockUnit (ofSample (QuC e) x) z} =
        ⋂ z ∈ Qu e, ({x | |(ofSample (QuC e) x).1 z| ≤ 1} ∩ {x | |(ofSample (QuC e) x).2.1 z| ≤ 1} ∩
          {x | |(ofSample (QuC e) x).2.2 z| ≤ 1}) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, QPCyl.BlockUnit, field, transverse,
        bond, and_assoc]
    rw [this]
    exact MeasurableSet.biInter (Set.to_countable _) fun z _ =>
      ((measurableSet_le (measurable_ofSample_1 _ z).abs measurable_const).inter
        (measurableSet_le (measurable_ofSample_2 _ z).abs measurable_const)).inter
        (measurableSet_le (measurable_ofSample_3 _ z).abs measurable_const)
  have hM : MeasurableSet {x : crd (QuC e) → ℝ | ∀ z ∈ c.mask, z ∈ Qu e →
      (F.n γ).τ0 ≤ |transverse (ofSample (QuC e) x) z|} := by
    have : {x : crd (QuC e) → ℝ | ∀ z ∈ c.mask, z ∈ Qu e →
        (F.n γ).τ0 ≤ |transverse (ofSample (QuC e) x) z|} =
        ⋂ z ∈ c.mask, ({x | z ∈ Qu e} ᶜ ∪ {x | (F.n γ).τ0 ≤ |(ofSample (QuC e) x).2.1 z|}) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, transverse, imp_iff_not_or]
    rw [this]
    exact MeasurableSet.biInter (Set.to_countable _) fun z _ =>
      (MeasurableSet.const _).compl.union
        (measurableSet_le measurable_const (measurable_ofSample_2 _ z).abs)
  have e2 : QPGhE.domF T F γ L e c (QPGhE.zeroClsF T F γ) =
      ({x : crd (QuC e) → ℝ | ∀ z ∈ Qu e, QPCyl.BlockUnit (ofSample (QuC e) x) z} ∩
        {x : crd (QuC e) → ℝ | ∀ z ∈ c.mask, z ∈ Qu e →
          (F.n γ).τ0 ≤ |transverse (ofSample (QuC e) x) z|}) ∩
        extB e ⁻¹' ({y : coords e → ℝ | ∀ p ∈ c.piv,
          y ∈ gateSetH T F γ L e c p ∧ y ∈ gapSetH T F γ L e c p} ∩
          {y : coords e → ℝ | ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k,
            QUBxRowsRef.bbox F γ L k q.2.2 ⊆ Qu e →
            I1WAgree.GapOK (WT F T.fp γ (ofBox e y)) (ofBox e y) 0
              (zeroBad (F.Pr γ (ofBox e y)) (QPGhE.tstCls c k)
                (FC.wPassC T.fp (WT F T.fp γ (ofBox e y))
                  (runHF F T.fp γ L e (rowOf c) c.hist (QPGhE.tstCls c) y k))) q}) := by
    ext x
    simp only [QPGhE.domF, QPGhE.Wc, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, and_assoc]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (forall₂_congr fun p _ => ?_)
      (forall_congr' fun k => forall₂_congr fun q _ => imp_congr_right fun _ => ?_)))
    · rw [frunF_eq_runHF T F γ L e c x (p.k + 1), zF_eq T F γ L e c x p.k, ← ofBox_extB]
      exact Iff.rfl
    · rw [zF_eq T F γ L e c x k, ← ofBox_extB]
  rw [e2]
  exact (hU.inter hM).inter (measurable_extB e (hG.inter (measurableSet_birthsH T F γ L e c hD hPar)))

end Dom

/-- **`domF` is Borel at F3** (`F3 P qStar`, `T3 P qStar`), for the ghost-free filter family: no hypothesis. -/
theorem measurableSet_domF_zero_F3 (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) :
    MeasurableSet (QPGhE.domF (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ L e c
      (QPGhE.zeroClsF (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ)) :=
  measurableSet_domF_zero _ _ γ L e c (dBorel_F3 P QUConst.qStar L) QPMRStar.parBorel_qStar

end QPS8
