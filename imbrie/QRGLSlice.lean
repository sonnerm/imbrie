import imbrie.QRGLZone
import imbrie.QXFinal3
import imbrie.QRM11P
import imbrie.QRM11A

/-! # QRGLSlice · M11 `SliceHomR` at the records from its two run leaves; the `geo` field from them

Log: `imbrie/QR_GEOL_log.md`. New file; no existing file edited.

`QRM11L.allRec_sliceHomR` needs four inputs; two are already theorems at every record
(`QRM11P.pq_allRec_pivInQuC`: pivot boxes in `QuC e`; `QRM11A.allRec_actInLam`: row windows in `Λ`). So
* **`allRec_sliceHomR_of_run`**: `AllRec … SliceHomR` from `AllRec … BirthLocOwnR` (L1, values-locality at the
  own core) and `RunScl` (G1, run homogeneity) only, any `T F γ G C d* cut`;
* **`geoOpenRg_F3g_run`**: the top's `geo` field from `CollarStripPt`, `BirthLocOwnR`, `RunScl`, `RestRec`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRGL

open ImbrieModel QXFinal3

/-- **`AllRec SliceHomR` from the two run leaves** (L1 `BirthLocOwnR` at every record, G1 `RunScl`). -/
theorem allRec_sliceHomR_of_run {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {γ : ℝ} {G : QPBXTCCertP.DRGeoP}
    {C : I1BRun.Consts} {dstar : ℝ} {cut : QPBXTCStop.CutFam F γ}
    (hL : QPBXTCCertP.AllRec F γ cut (QRM11L.BirthLocOwnR T F γ G C dstar))
    (hR : ∀ L e c, QRM11L.RunScl T F γ L e c) :
    QPBXTCCertP.AllRec F γ cut (QRM11.SliceHomR T F γ G C dstar) :=
  QRM11L.allRec_sliceHomR hL hR (QRM11P.pq_allRec_pivInQuC F γ cut) (QRM11A.allRec_actInLam F γ cut)

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **The `geo` input of the top** from `CollarStripPt`, M11's two run leaves and `RestRec`. -/
theorem geoOpenRg_F3g_run (P : DisorderLaw) (G : QPBXTCCertP.DRGeoP) {γ : ℝ}
    (hγ : (F3g Crec P QUConst.qStar).InRange γ) (Ld : QPGeoFz.Ledg) (sp : ℕ → ℝ)
    (hs : QRM12ZL.CollarStripPt Crec P QUConst.qStar (T3g Crec P QUConst.qStar).fp γ)
    (hL : QPBXTCCertP.AllRec (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRM11L.BirthLocOwnR (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ G (QUFin.Csg Crec hγ) 2))
    (hRS : ∀ L e c, QRM11L.RunScl (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ L e c)
    (hR : QRM12N.RestRec P QUConst.qStar γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) G
      (QUFin.Csg Crec hγ) 2 Ld sp) :
    QPSpine.GeoOpenRg Crec P G hγ Ld :=
  geoOpenRg_F3g_gl P G hγ Ld sp hs (allRec_sliceHomR_of_run hL hRS) hR

end QRGL
