import imbrie.QFGeoAuditR1
import imbrie.QRGenTopKP
import imbrie.QPSpineSel
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QRGeoKP
import imbrie.QXFinal3

/-! # QFGeoAuditR1Top · the `geo` FIELD of `TopInputsGPg` from the `t2s` field, `CollarStripPt` and `RestRec`

Log: `imbrie/QF_GEO_log_r1F.md`. New file; no existing file edited.

`geoField_of_t2s` has the field's type verbatim (`G := geoIP`, `Ld := ledSpg`), as `QR3P.Gen.geoField_of_gc`
does for the older route; `topInputs_of_t2s` checks it by building the structure. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel QPT2Cat QPBXTC
open QPSpine QXFinal3

namespace QFGeoAuditR1Top
open QR3P.Gen QRGeoKP

/-- **The `geo` field of `TopInputsGPg`** from `CollarStripPt`, the class step (the `t2s` field) and `RestRec`
at `geoIP`, `ledSpg`. -/
theorem geoField_of_t2s {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) (sp : ℕ → ℝ)
    (hs : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QRM12ZL.CollarStripPt Crec P QUConst.qStar (T3g Crec P QUConst.qStar).fp γ)
    (ht : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QULt.ClsStepB (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ 0 4000)
    (hR : ∀ γ (hγ : (F3g Crec P QUConst.qStar).InRange γ),
      QRM12N.RestRec (Crec := Crec) P QUConst.qStar γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
        (geoIP (F3g Crec P QUConst.qStar) γ (ι γ)) (QUFin.Csg Crec hγ) 2 (ledSpg Crec P γ) sp) :
    ∀ γ (hγ : (F3g Crec P QUConst.qStar).InRange γ),
      (GeoOpenRg Crec) P (geoIP (F3g Crec P QUConst.qStar) γ (ι γ)) hγ (ledSpg Crec P γ) :=
  fun γ hγ => QFGeoAuditR1.geoOpenRg_F3g_of_t2s P _ hγ _ sp (hs γ hγ) (ht γ hγ) (hR γ hγ)

/-- **Consumer check**: the structure `TopInputsGPg` from its other four fields, `CollarStripPt` and `RestRec`. -/
theorem topInputs_of_t2s {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) (sp : ℕ → ℝ)
    (hcls : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QRYC.ClsSlotsg Crec P γ (geoIP (F3g Crec P QUConst.qStar) γ (ι γ)))
    (hinert : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      (QRYS.InertSelWg Crec) P γ (geoIP (F3g Crec P QUConst.qStar) γ (ι γ)))
    (ht : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QULt.ClsStepB (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ 0 4000)
    (htI : (QRSM.TypeISrcg Crec) P)
    (hs : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QRM12ZL.CollarStripPt Crec P QUConst.qStar (T3g Crec P QUConst.qStar).fp γ)
    (hR : ∀ γ (hγ : (F3g Crec P QUConst.qStar).InRange γ),
      QRM12N.RestRec (Crec := Crec) P QUConst.qStar γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
        (geoIP (F3g Crec P QUConst.qStar) γ (ι γ)) (QUFin.Csg Crec hγ) 2 (ledSpg Crec P γ) sp) :
    TopInputsGPg Crec P ι :=
  ⟨hcls, hinert, geoField_of_t2s P ι sp hs ht hR, ht, htI⟩

end QFGeoAuditR1Top
