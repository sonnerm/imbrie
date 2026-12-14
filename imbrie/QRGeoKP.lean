import imbrie.QRYShF3g
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertYH
import imbrie.QPBXTCCls
import imbrie.QPBXTCStopRule
import imbrie.QPGeoFzNum
import imbrie.QPPiv9aRep
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QRYShM
import imbrie.QUY2Erase
import imbrie.QXFinal3

/-! # QRGeoKP · the spine geometry with `safeK⁺` (M12 decision D1, geometry half)

Log: `QR_GEOKP_log.md`. New file; nothing edited.  `geoIP ι` is `QPSpine.geoI` with `safe := safeKP F γ 318`.
`PivSafeE` reads `G` only through `G.safe`, so `pivSafeEP_F3g` transfers to every `geoIP ι`. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cat
  QPBXTCStop QXFinal3 QPGeoFz QPPiv9a QRYShM QPBXTCCls
  QPBXTCCertP QPBXTCCertYH QUY2Erase

namespace QRGeoKP

/-- **`geoI` with `safeK⁺` at `c⁺ = 318`**: `dist = distK`, `cg = 1`, `safe = safeKP F γ 318`, `inert = ι`. -/
def geoIP (F : RuleFam) (γ : ℝ) (ι : T2Class → KRow → PX.FH.BirthRec → Prop) : DRGeoP :=
  ⟨distK, 1, safeKP F γ 318, ι⟩

theorem geoIP_cg (F : RuleFam) (γ : ℝ) (ι : T2Class → KRow → PX.FH.BirthRec → Prop) :
    (geoIP F γ ι).cg = 1 := rfl

/-- `PivSafeE` depends on the geometry only through `G.safe`. -/
theorem pivSafeE_congr {F : RuleFam} {γ : ℝ} {cut : CutFam F γ} {G G' : DRGeoP} {k : YConsts}
    {pr : ClsPar} {zs ps : ZsO F γ} (h : G.safe = G'.safe) :
    PivSafeE F γ cut G k pr zs ps ↔ PivSafeE F γ cut G' k pr zs ps := by
  unfold PivSafeE; rw [h]

/-- **`PivSafeE` at `geoIP ι` on F3g** (transfer of `QRYShF3g.pivSafeEP_F3g` by unfolding). -/
theorem pivSafeEP_F3g_ι {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : Par} {γ : ℝ}
    (ι : T2Class → KRow → PX.FH.BirthRec → Prop)
    (hγ : (F3g Crec P q).InRange γ) (cut : CutFam (F3g Crec P q) γ) (k : YConsts) (pr : ClsPar)
    (hKA : QPDRP9.cQneed (F3g Crec P q) ≤ pr.KA) (zs ps : ZsO (F3g Crec P q) γ) :
    PivSafeE (F3g Crec P q) γ cut (geoIP (F3g Crec P q) γ ι) k pr zs ps :=
  (pivSafeE_congr (G := QRYShF3g.geoP (F3g Crec P q) γ 318) (G' := geoIP (F3g Crec P q) γ ι) rfl).1
    (QRYShF3g.pivSafeEP_F3g 318 le_rfl hγ cut k pr hKA zs ps)

section Consts
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) {γ : ℝ}
  (hγ : (F3g Crec P QUConst.qStar).InRange γ)

/-- **`YThrF3Cg` at `geoIP ι`** (it reads `G` only through `cg`). -/
theorem yThrF3C_geoIPg (ι : T2Class → KRow → PX.FH.BirthRec → Prop) :
    (YThrF3Cg Crec) P γ (geoIP (F3g Crec P QUConst.qStar) γ ι) (QUFin.Csg Crec hγ) 2
      (QUFin.βBsg Crec P) (9 / 10) (uFzg Crec P γ) (vFzg Crec P γ) (KFzg Crec P γ) (δFzg Crec P γ) :=
  have h := (yThrF3C_fzg (Crec := Crec)) P hγ
  { bt_pos := h.bt_pos, bt_six := h.bt_six, bt_eps := h.bt_eps, dstar_nonneg := h.dstar_nonneg
    delta := h.delta, small_c0 := h.small_c0, cg_ge := h.cg_ge, tag_one := h.tag_one
    u_nonneg := h.u_nonneg, v_nonneg := h.v_nonneg, K_nonneg := h.K_nonneg, δ0_pos := h.δ0_pos
    up_u := h.up_u, up_v := h.up_v, up_K := h.up_K, up_δ := h.up_δ }

end Consts

end QRGeoKP
