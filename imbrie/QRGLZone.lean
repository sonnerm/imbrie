import imbrie.QPBXTCCertP
import imbrie.QPGeoFzRows
import imbrie.QRCapL
import imbrie.QRCLPComp
import imbrie.QRGCFields
import imbrie.QRM12N2
import imbrie.QXFinal3

/-! # QRGLZone · `ZoneRec` proved; the `geo` field without `CompPrimFlipS` and `ZoneRec`

Log: `imbrie/QR_GEOL_log.md`. New file; no existing file edited.

* **`zoneRec_F3g`**: `QRM12N.ZoneRec P q γ cut` for every `cut`, from `QRCapL.zoneCtxGOn_recC_F3g_cf`
  (zone context on `D_c^{gap}` from `CapFail` and `ClsTestsIn`), `QRGC.clsTestsIn_recC_F3g` (`ClsTestsIn` at every
  point of `D_c^{gap}`) and `QRM12ZC.row_clock_le` (`h.t ≤ j` for the rows of a record class).
* `CompPrimFlipS` was already proved (`QRCLP.compPrimFlipS`, `QRCLPComp.lean`); the handoff's `geo` row was stale.
* **`geoOpenRg_F3g_gl`**: `QRGC.geoOpenRg_F3g_gc` with both discharged. Open inputs left: `CollarStripPt`,
  `AllRec … SliceHomR`, `RestRec`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRGL

open ImbrieModel QPBXTCCertP QXFinal3 QPGeoFz QRM12N

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`ZoneRec` holds** (W3: the zone context of every kept row of every record class, on `D_c^{gap}`). -/
theorem zoneRec_F3g (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    (cut : QPBXTCStop.CutFam (F3g Crec P q) γ) : ZoneRec P q γ cut := by
  intro L ω j i t hcap pv τ hτ keep h hrow
  exact QRCapL.zoneCtxGOn_recC_F3g_cf P q hγ i hcap pv keep τ h
    (QRM12ZC.row_clock_le hτ pv keep hrow)
    (fun _ hx => QRGC.clsTestsIn_recC_F3g P q hγ hcap.1 i pv keep τ hx)

/-- **The `geo` input of the top** with `CompPrimFlipS` and `ZoneRec` discharged. -/
theorem geoOpenRg_F3g_gl (P : DisorderLaw) (G : DRGeoP) {γ : ℝ}
    (hγ : (F3g Crec P QUConst.qStar).InRange γ) (Ld : Ledg) (sp : ℕ → ℝ)
    (hs : QRM12ZL.CollarStripPt Crec P QUConst.qStar (T3g Crec P QUConst.qStar).fp γ)
    (hS : AllRec (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRM11.SliceHomR (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ G (QUFin.Csg Crec hγ) 2))
    (hR : RestRec P QUConst.qStar γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) G
      (QUFin.Csg Crec hγ) 2 Ld sp) :
    QPSpine.GeoOpenRg Crec P G hγ Ld :=
  QRGC.geoOpenRg_F3g_gc P G hγ Ld sp QRCLP.compPrimFlipS hs hS
    (zoneRec_F3g P QUConst.qStar hγ _) hR

end QRGL
