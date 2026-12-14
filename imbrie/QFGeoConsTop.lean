import imbrie.QFGeoConsSlice
import imbrie.QFGeoConsLink
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL

/-! # QFGeoConsTop · the `geo` field from the restricted locality leaf, with the two `GapQ` links proved

Log: `imbrie/QF_GEO_CONS_log.md`. New file; no existing file edited.

`geoOpenRg_F3g_locQ'` is `QFGeoConsSlice.geoOpenRg_F3g_locQ` with `hD`, `hS` discharged by
`QFGeoConsLink.gapQDom_F3g` and `QFGeoConsLink.gapQScl_F3g`. Open inputs left: `CollarStripPt`,
`AllRec BirthLocOwnRQ` (the restricted locality leaf), `RestRec`.
-/

set_option autoImplicit false

noncomputable section

namespace QFGeoConsTop

open ImbrieModel QPBXTCCertP

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **(C) The top's `geo` field** from `CollarStripPt`, `AllRec BirthLocOwnRQ` and `RestRec` only. -/
theorem geoOpenRg_F3g_locQ' (P : DisorderLaw) (G : DRGeoP) {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) (Ld : QPGeoFz.Ledg) (sp : ℕ → ℝ)
    (hs : QRM12ZL.CollarStripPt Crec P QUConst.qStar (QXFinal3.T3g Crec P QUConst.qStar).fp γ)
    (hL : AllRec (QXFinal3.F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3g Crec P QUConst.qStar) γ (2 / 3))
      (QFGeoFrz.BirthLocOwnRQ (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ G
        (QUFin.Csg Crec hγ) 2))
    (hR : QRM12N.RestRec P QUConst.qStar γ (QPBXTCLink.cutYO (QXFinal3.F3g Crec P QUConst.qStar) γ (2 / 3)) G
      (QUFin.Csg Crec hγ) 2 Ld sp) :
    QPSpine.GeoOpenRg Crec P G hγ Ld :=
  QFGeoConsSlice.geoOpenRg_F3g_locQ P G hγ Ld sp hs hL
    (QFGeoConsLink.gapQDom_F3g P QUConst.qStar γ) (QFGeoConsLink.gapQScl_F3g P QUConst.qStar γ) hR

end QFGeoConsTop
