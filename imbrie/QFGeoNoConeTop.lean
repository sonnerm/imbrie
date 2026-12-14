import imbrie.QFGeoNoCone
import imbrie.QFGeoAuditR1Top
import imbrie.QFT2sKeyCGeoTop
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPGeoFzRows
import imbrie.QPSpineSel
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QRGeoKP
import imbrie.QXFinal3

/-! # QFGeoNoConeTop · consumer check: the `geo` field from `CollarStripPt`, the `t2s` field and W6 at the spread `−1`

QA workflow, geo, round 2, Fable lead (audit call). Log: `imbrie/QF_GEO_log_r2F.md` part B §B5. New file; no
existing file edited.

`geoField_of_frozen0`: the consumer `QFGeoAuditR1Top.geoField_of_t2s` accepts the spread `sp := fun _ => -1`, at
which `RestRec` is `FrozenGR` alone (`QFGeoNoCone.restRec_negSp`). The conclusion is the `geo` field of
`TopInputsGPg` verbatim (`G := geoIP`, `Ld := ledSpg`). This is a check of what the reduction `RestRec` asks at
its weakest spread, not a route decision. `geoField_of_frozen0_S` is the same through the t2s lead's step-form
strip `QFT2sStepF.CollarStripPtS` (`QFT2sKeyCGeoTop.geoField_of_t2s_S`, the consumer of record since SYNC 03:30). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel QPT2Cat QPBXTC
open QPSpine QPGeoFz QPBXTCCertP QXFinal3
open QPBXTCCert

namespace QFGeoNoConeTop
open QRGeoKP

/-- **The `geo` field of `TopInputsGPg` from `CollarStripPt`, the class step (the `t2s` field) and W6
(`FrozenGR`) on the rows with no frozen birth** (spread `−1`), at every record class, admissible plan, row and
own witness. -/
theorem geoField_of_frozen0 {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (hs : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QRM12ZL.CollarStripPt Crec P QUConst.qStar (T3g Crec P QUConst.qStar).fp γ)
    (ht : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QULt.ClsStepB (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ 0 4000)
    (hF : ∀ γ (hγ : (F3g Crec P QUConst.qStar).InRange γ),
      AllRec (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
        fun L e n c =>
          ∀ Pl : Plan (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ L e n c (QUFin.Csg Crec hγ) 2,
            AdmP (geoIP (F3g Crec P QUConst.qStar) γ (ι γ)) Pl → ∀ v o,
              OwnAt (geoIP (F3g Crec P QUConst.qStar) γ (ι γ)) Pl v o →
            QPFRowRad.FrozenGR
              (QRRA.routeAC (QRM12N.rowC (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ
                (fun _ => (-1 : ℝ)) L e c (c.rows.get v)))
              (QPFRowRad.JointP
                (QPGateL.domRGap (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ L e c)
                (Pl.d.pivot (Pl.d.group v)))
              (OwnW.lead (QRM11.prov (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ) L e c
                (c.rows.get v) o)
              (QPDR.piv (Pl.d.pivot (Pl.d.group v)))
              (fun k => betaFz (QUFin.Csg Crec hγ) 2 (Pl.kind v k))) :
    ∀ γ (hγ : (F3g Crec P QUConst.qStar).InRange γ),
      (GeoOpenRg Crec) P (geoIP (F3g Crec P QUConst.qStar) γ (ι γ)) hγ (ledSpg Crec P γ) :=
  QFGeoAuditR1Top.geoField_of_t2s P ι (fun _ => (-1 : ℝ)) hs ht fun γ hγ =>
    QFGeoNoCone.restRec_negSp P QUConst.qStar γ _ _ _ 2 _ (by show (0 : ℝ) ≤ 3 / 2; norm_num) (hF γ hγ)

/-- **The same through the step-form strip** `QFT2sStepF.CollarStripPtS` (the collar leaf of record for `geo`,
SYNC 03:30): the `geo` field from the strip, the `t2s` field and W6 on the rows with no frozen birth. -/
theorem geoField_of_frozen0_S {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (hs : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QFT2sStepF.CollarStripPtS Crec P QUConst.qStar (T3g Crec P QUConst.qStar).fp γ)
    (ht : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QULt.ClsStepB (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ 0 4000)
    (hF : ∀ γ (hγ : (F3g Crec P QUConst.qStar).InRange γ),
      AllRec (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
        fun L e n c =>
          ∀ Pl : Plan (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ L e n c (QUFin.Csg Crec hγ) 2,
            AdmP (geoIP (F3g Crec P QUConst.qStar) γ (ι γ)) Pl → ∀ v o,
              OwnAt (geoIP (F3g Crec P QUConst.qStar) γ (ι γ)) Pl v o →
            QPFRowRad.FrozenGR
              (QRRA.routeAC (QRM12N.rowC (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ
                (fun _ => (-1 : ℝ)) L e c (c.rows.get v)))
              (QPFRowRad.JointP
                (QPGateL.domRGap (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ L e c)
                (Pl.d.pivot (Pl.d.group v)))
              (OwnW.lead (QRM11.prov (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ) L e c
                (c.rows.get v) o)
              (QPDR.piv (Pl.d.pivot (Pl.d.group v)))
              (fun k => betaFz (QUFin.Csg Crec hγ) 2 (Pl.kind v k))) :
    ∀ γ (hγ : (F3g Crec P QUConst.qStar).InRange γ),
      (GeoOpenRg Crec) P (geoIP (F3g Crec P QUConst.qStar) γ (ι γ)) hγ (ledSpg Crec P γ) :=
  QFT2sKeyCGeoTop.geoField_of_t2s_S P ι (fun _ => (-1 : ℝ)) hs ht fun γ hγ =>
    QFGeoNoCone.restRec_negSp P QUConst.qStar γ _ _ _ 2 _ (by show (0 : ℝ) ≤ 3 / 2; norm_num) (hF γ hγ)

end QFGeoNoConeTop
