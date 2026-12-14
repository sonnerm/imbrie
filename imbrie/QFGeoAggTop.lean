import imbrie.QFGeoAgg
import imbrie.QFGeoNoConeTop
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPGeoFzRows
import imbrie.QPSpineSel
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QRGeoKP
import imbrie.QXFinal3

/-! # QFGeoAggTop · consumer check: the `geo` field from the strip, the `t2s` field and `RestRecS` (sum form)

QA workflow, geo, round 3, Fable lead. Log: `imbrie/QF_GEO_log_r3F.md` §3. New file; no existing file edited.

* `RestRecS P q γ cut G C dstar sp`: `QFGeoAgg.RestLeafS` at every record class, admissible plan, row and own
  witness (the quantifiers of `QRM12N.RestRec`; no ledger: the sum form does not read one).
* `allRec_frozen0_of_S`: `RestRecS` at any spread gives W6 at the spread `−1` at every record class (the support
  fields of the two rows come from the step-form strip, `QFT2sKeyCGeo.fields_recC_F3g'S`).
* **`geoField_of_restS`**: the `geo` field of `TopInputsGPg`, verbatim, from `QFT2sStepF.CollarStripPtS`, the
  class step `ClsStepB … 0 4000` (the `t2s` field) and `RestRecS` at a spread of the prover's choice.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel QPT2Cat QPBXTC
open QPSpine QPGeoFz QPBXTCCertP QXFinal3
open QPBXTCCert

namespace QFGeoAggTop
open QRGeoKP

section Rec
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **OPEN (W4–W7 in sum form)**: `QFGeoAgg.RestLeafS` at every record class, admissible plan, row and own
witness, at the cone spread `sp`. -/
def RestRecS (P : DisorderLaw) (q : Par) (γ : ℝ) (cut : QPBXTCStop.CutFam (F3g Crec P q) γ) (G : DRGeoP)
    (C : I1BRun.Consts) (dstar : ℝ) (sp : ℕ → ℝ) : Prop :=
  AllRec (F3g Crec P q) γ cut fun L e n c => ∀ Pl : Plan (T3g Crec P q) (F3g Crec P q) γ L e n c C dstar,
    AdmP G Pl → ∀ v o, OwnAt G Pl v o →
      QFGeoAgg.RestLeafS (T3g Crec P q) (F3g Crec P q) γ (QRM11.prov (T3g Crec P q) (F3g Crec P q) γ) C dstar
        sp Pl v o

/-- **`RestRecS` at any spread gives W6 at the spread `−1`** at every record class, admissible plan, row and own
witness (the hypothesis of `QFGeoNoCone.restRec_negSp`). -/
theorem allRec_frozen0_of_S (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    (hs : QFT2sStepF.CollarStripPtS Crec P q (T3g Crec P q).fp γ)
    {cut : QPBXTCStop.CutFam (F3g Crec P q) γ} (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (sp : ℕ → ℝ)
    (hz : QRM12N.ZoneRec P q γ cut) (hR : RestRecS P q γ cut G C dstar sp) :
    AllRec (F3g Crec P q) γ cut fun L e n c =>
      ∀ Pl : Plan (T3g Crec P q) (F3g Crec P q) γ L e n c C dstar, AdmP G Pl → ∀ v o, OwnAt G Pl v o →
        QPFRowRad.FrozenGR
          (QRRA.routeAC (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ (fun _ => (-1 : ℝ)) L e c (c.rows.get v)))
          (QPFRowRad.JointP (QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L e c) (Pl.d.pivot (Pl.d.group v)))
          (OwnW.lead (QRM11.prov (T3g Crec P q) (F3g Crec P q) γ) L e c (c.rows.get v) o)
          (QPDR.piv (Pl.d.pivot (Pl.d.group v))) (fun k => betaFz C dstar (Pl.kind v k)) := by
  intro L ω j i t hcap pv τ hτ hne keep Pl hP v o ho
  have hrow := List.get_mem (recC (F3g Crec P q) γ L ω j i pv keep τ).rows v
  have hzr := hz L ω j i t hcap pv τ hτ keep _ hrow
  have hS : ∀ sp' : ℕ → ℝ, QRM12N.SuppLeaf (T3g Crec P q) (F3g Crec P q) γ C dstar sp' Pl v := fun sp' =>
    QFT2sKeyCGeo.fields_recC_F3g'S P q hγ hs hcap.1 i pv keep hτ _ hrow _
      (fun x y hxy => ⟨hxy.1, hxy.2.1⟩) hzr
  obtain ⟨g1, c1, t1⟩ := hS sp
  obtain ⟨g0, -, -⟩ := hS (fun _ => (-1 : ℝ))
  have hRl : QFGeoAgg.RestLeafS (T3g Crec P q) (F3g Crec P q) γ (QRM11.prov (T3g Crec P q) (F3g Crec P q) γ)
      C dstar sp Pl v o := hR L ω j i t hcap pv τ hτ hne keep Pl hP v o ho
  exact QFGeoAgg.frozen0_of_restLeafS (T := T3g Crec P q) (F := F3g Crec P q) (γ := γ)
    (Λp := QRM11.prov (T3g Crec P q) (F3g Crec P q) γ) (C := C) (dstar := dstar) (sp := sp) rfl
    (QPDFull.Dfull_canon L) Pl v o g1 c1 t1 g0 hRl

end Rec

/-- **The `geo` field of `TopInputsGPg` from the step-form strip, the class step (the `t2s` field) and the
analytic leaves in sum form** at a cone spread of the prover's choice. -/
theorem geoField_of_restS {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) (sp : ℕ → ℝ)
    (hs : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QFT2sStepF.CollarStripPtS Crec P QUConst.qStar (T3g Crec P QUConst.qStar).fp γ)
    (ht : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QULt.ClsStepB (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ 0 4000)
    (hR : ∀ γ (hγ : (F3g Crec P QUConst.qStar).InRange γ),
      RestRecS (Crec := Crec) P QUConst.qStar γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
        (geoIP (F3g Crec P QUConst.qStar) γ (ι γ)) (QUFin.Csg Crec hγ) 2 sp) :
    ∀ γ (hγ : (F3g Crec P QUConst.qStar).InRange γ),
      (GeoOpenRg Crec) P (geoIP (F3g Crec P QUConst.qStar) γ (ι γ)) hγ (ledSpg Crec P γ) :=
  QFGeoNoConeTop.geoField_of_frozen0_S P ι hs ht fun γ hγ =>
    allRec_frozen0_of_S P QUConst.qStar hγ (hs γ hγ) _ _ 2 sp
      (QRGL.zoneRec_F3g P QUConst.qStar hγ _) (hR γ hγ)

end QFGeoAggTop
