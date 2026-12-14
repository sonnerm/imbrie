import imbrie.QFGeoAuditR3Top
import imbrie.QFT2sAuditR3
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QXFinal3

/-! # QFGeoGoalR3 · the common target of record with `geo`'s branch as of round 3

QA workflow, geo, round 3, Fable lead (audit call). Log: `imbrie/QF_GEO_log_r3F.md` part B §B8. New file; no
existing file edited.

`QFT2sAuditR3.qaStatement_of_leavesR3` (the common target of record, SYNC 04:11) names for `geo` the leaves
`SepLeafs` and `RestRingLeafs` at a spread `sp` (i.e. `RestRec` with the per-birth W7 `WDecayOff` at the ledger
`ledSpg`). After decision D-G1 the leaf of record of `geo` is the row leaf in sum/product form. Its consumer does
not need (SEP): it lands in `RestRec` at the spread `−1`, where nothing is frozen.

* `restLeafs_neg_of_rowRecP`: `QFInrTopGoal.RestLeafs P ι (fun _ => −1)` from the step-form strip, the `t2s`
  field, the clocked gauge-side facts and the row leaves at a spread and ledger of the prover's choice.
* **`qaStatement_of_leavesR3G`**: `QFT2sAuditR3.qaStatement_of_leavesR3` with the two `geo` hypotheses `hSep`,
  `hRestR` replaced by `hLd`, `hG`, `hRow`; every other hypothesis verbatim.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QFGeoGoalR3

open ImbrieModel QPT2Cat QXFinal3

/-- **`RestLeafs` at the spread `−1` from `geo`'s leaves of round 3.** -/
theorem restLeafs_neg_of_rowRecP (P : DisorderLaw)
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) (sp : ℕ → ℝ) (Ld : ℝ → QPGeoFz.Ledg)
    (hs : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QFT2sStepF.CollarStripPtS QRPC.ConstRec.new P QUConst.qStar (T3g QRPC.ConstRec.new P QUConst.qStar).fp γ)
    (ht : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QULt.ClsStepB (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ 0 4000)
    (hLd : ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
      QFGeoAuditR3Top.LedS (Ld γ) (QUFin.Csg QRPC.ConstRec.new hγ) 2)
    (hG : ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
      QPBXTCCertP.AllRec (F3g QRPC.ConstRec.new P QUConst.qStar) γ
        (QPBXTCLink.cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3))
        fun L e n c => QFGeoAuditR3.GaugeFactsC (T3g QRPC.ConstRec.new P QUConst.qStar)
          (F3g QRPC.ConstRec.new P QUConst.qStar) γ sp
          (QRGeoKP.geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ))
          (QUFin.Csg QRPC.ConstRec.new hγ) 2 L e n c)
    (hRow : ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
      QFGeoAuditR3Top.RowRecP (Crec := QRPC.ConstRec.new) P QUConst.qStar γ
        (QPBXTCLink.cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3))
        (QRGeoKP.geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ))
        (QUFin.Csg QRPC.ConstRec.new hγ) 2 (Ld γ) sp) :
    QFInrTopGoal.RestLeafs P ι (fun _ => (-1 : ℝ)) :=
  fun γ hγ =>
    QFGeoNoCone.restRec_negSp P QUConst.qStar γ _ _ _ 2 _ (by show (0 : ℝ) ≤ 3 / 2; norm_num)
      (QFGeoAggTop.allRec_frozen0_of_S P QUConst.qStar hγ (hs γ hγ) _ _ 2 sp
        (QRGL.zoneRec_F3g P QUConst.qStar hγ _)
        (QFGeoAuditR3Top.restRecS_of_rowRecP P QUConst.qStar hγ (hs γ hγ) (ht γ hγ) _ _ 2 sp (Ld γ)
          (hLd γ hγ) (QRGL.zoneRec_F3g P QUConst.qStar hγ _) (hG γ hγ) (hRow γ hγ)))

/-- **COMMON TARGET with `geo`'s branch of round 3.** `QFT2sAuditR3.qaStatement_of_leavesR3` with `hSep`,
`hRestR` replaced by the ledger conditions `hLd`, the clocked gauge-side facts `hG` and the row leaves `hRow`
(spread `sp` and ledger `Ld` of the prover's choice); the other hypotheses verbatim. Open leaves of `geo` here:
`GaugeFactsC` and `RowRecP` (and the three point leaves of the collar strip, shared). -/
theorem qaStatement_of_leavesR3G (P : DisorderLaw) (sp : ℕ → ℝ) (Ld : ℝ → QPGeoFz.Ledg)
    {Ka Kj Kl Kr : ℕ} (hK : Ka + Kj + Kl + Kr ≤ 122716)
    (ha : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.AncBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) Ka)
    (hj : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.JmpBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) Kj)
    (hl : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.LeafBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) Kl)
    (hr : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.RotBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) Kr)
    (hops : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.OpsBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) 20000)
    (window : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.LabelBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) 35000)
    -- cls
    (hTail : QFInrTopGoalR1.TailCoverLeaf P)
    -- geo: the clocked gauge-side facts and the row leaves, at the spread `sp` and the ledger `Ld`
    (hLd : ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
      QFGeoAuditR3Top.LedS (Ld γ) (QUFin.Csg QRPC.ConstRec.new hγ) 2)
    (hG : ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
      QPBXTCCertP.AllRec (F3g QRPC.ConstRec.new P QUConst.qStar) γ
        (QPBXTCLink.cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3))
        fun L e n c => QFGeoAuditR3.GaugeFactsC (T3g QRPC.ConstRec.new P QUConst.qStar)
          (F3g QRPC.ConstRec.new P QUConst.qStar) γ sp
          (QRGeoKP.geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ QRCI.iTop)
          (QUFin.Csg QRPC.ConstRec.new hγ) 2 L e n c)
    (hRow : ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
      QFGeoAuditR3Top.RowRecP (Crec := QRPC.ConstRec.new) P QUConst.qStar γ
        (QPBXTCLink.cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3))
        (QRGeoKP.geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ QRCI.iTop)
        (QUFin.Csg QRPC.ConstRec.new hγ) 2 (Ld γ) sp)
    -- collar strip (geo, t2s completed half, Type I): the three point leaves at the keys `KQ`
    (hC : QFT2sGoal.CoreLeafKQ P) (hL : QFT2sGoal.PadLeafKQ P .L) (hR : QFT2sGoal.PadLeafKQ P .R)
    -- t2s: class core, gap tests below the clock at the class point, formal comparisons
    (hcC : QFT2sGoal.ClsCoreLeaf P)
    (hT : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QFT2sR3Frz.ClsTestsStmt QRPC.ConstRec.new P QUConst.qStar γ)
    (hmF : ∀ s γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QFT2sR3Frz.ClsPadCmpF s (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ
        0 4000)
    -- typeI
    (ht1 : QFT2sGoal.T1PairLeaf P) (hrad : QFTyITop.RadDLeaf QRPC.ConstRec.new P) :
    ImbrieModel.QAStatement P :=
  have ht : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QULt.ClsStepB (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ 0 4000 :=
    QFT2sAuditR3.t2s_of_pt QRPC.ConstRec.new P QUConst.qStar hcC
      (fun s γ hγ => match s with
        | .L => hL γ hγ
        | .R => hR γ hγ) hT hmF
  QFTyIAudit2Q.qaStatement_3Q_topKP_pr P (fun _ => QRCI.iTop) hK ha hj hl hr hops window
    (QFT2sGoal.topInputsGPPr_of_leaves P (fun _ => QRCI.iTop) (fun _ => (-1 : ℝ)) hTail
      (fun γ _ => QFInrTop.inertSelWg_geoIP_top (Crec := QRPC.ConstRec.new) P γ)
      (restLeafs_neg_of_rowRecP P (fun _ => QRCI.iTop) sp Ld
        (fun γ hγ => QFT2sAuditR2.collarStripPtS_of_SQ QRPC.ConstRec.new
          (QFT2sAuditR2.collarStripPtSQ_of_three QRPC.ConstRec.new hγ (hC γ hγ) (hL γ hγ) (hR γ hγ)))
        ht hLd hG hRow) hC hL hR ht (QFTyIAudit2Q.priceIg_of_t1 ht1 hrad))

end QFGeoGoalR3
