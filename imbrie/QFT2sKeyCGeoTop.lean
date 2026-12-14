import imbrie.QFT2sKeyCGeo
import imbrie.QPSpineSel
import imbrie.QPT2CatCode
import imbrie.QRGenTopKP
import imbrie.QRGeoKP
import imbrie.QXFinal3

/-! # QFT2sKeyCGeoTop · the `geo` FIELD of `TopInputsGPg` with the step-form strip

Log: `QF_T2S_KEYC_log.md`. New file; nothing existing is edited. `QFGeoAuditR1Top.geoField_of_t2s` and
`topInputs_of_t2s` with `hs : ∀ γ, … → QRM12ZL.CollarStripPt …` replaced by
`hs : ∀ γ, … → QFT2sStepF.CollarStripPtS …`; everything else verbatim. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel QPT2Cat QPSpine QXFinal3

namespace QFT2sKeyCGeoTop
open QR3P.Gen QRGeoKP

/-- **The `geo` field of `TopInputsGPg`** from the step-form strip, the class step (the `t2s` field) and `RestRec`
(`QFGeoAuditR1Top.geoField_of_t2s` with `CollarStripPtS`). -/
theorem geoField_of_t2s_S {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) (sp : ℕ → ℝ)
    (hs : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QFT2sStepF.CollarStripPtS Crec P QUConst.qStar (T3g Crec P QUConst.qStar).fp γ)
    (ht : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QULt.ClsStepB (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ 0 4000)
    (hR : ∀ γ (hγ : (F3g Crec P QUConst.qStar).InRange γ),
      QRM12N.RestRec (Crec := Crec) P QUConst.qStar γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
        (geoIP (F3g Crec P QUConst.qStar) γ (ι γ)) (QUFin.Csg Crec hγ) 2 (ledSpg Crec P γ) sp) :
    ∀ γ (hγ : (F3g Crec P QUConst.qStar).InRange γ),
      (GeoOpenRg Crec) P (geoIP (F3g Crec P QUConst.qStar) γ (ι γ)) hγ (ledSpg Crec P γ) :=
  fun γ hγ => QFT2sKeyCGeo.geoOpenRg_F3g_of_t2s_S P _ hγ _ sp (hs γ hγ) (ht γ hγ) (hR γ hγ)

/-- **Consumer check**: the structure `TopInputsGPg` from its other four fields, the step-form strip and `RestRec`. -/
theorem topInputs_of_t2s_S {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) (sp : ℕ → ℝ)
    (hcls : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QRYC.ClsSlotsg Crec P γ (geoIP (F3g Crec P QUConst.qStar) γ (ι γ)))
    (hinert : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      (QRYS.InertSelWg Crec) P γ (geoIP (F3g Crec P QUConst.qStar) γ (ι γ)))
    (ht : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QULt.ClsStepB (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ 0 4000)
    (htI : (QRSM.TypeISrcg Crec) P)
    (hs : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QFT2sStepF.CollarStripPtS Crec P QUConst.qStar (T3g Crec P QUConst.qStar).fp γ)
    (hR : ∀ γ (hγ : (F3g Crec P QUConst.qStar).InRange γ),
      QRM12N.RestRec (Crec := Crec) P QUConst.qStar γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
        (geoIP (F3g Crec P QUConst.qStar) γ (ι γ)) (QUFin.Csg Crec hγ) 2 (ledSpg Crec P γ) sp) :
    TopInputsGPg Crec P ι :=
  ⟨hcls, hinert, geoField_of_t2s_S P ι sp hs ht hR, ht, htI⟩

end QFT2sKeyCGeoTop
