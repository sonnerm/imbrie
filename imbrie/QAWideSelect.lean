import imbrie.QAWide

/-! # Exact localization via the reduced auxiliary distance
Selection uses the same class budgets, tag sum, encoder and tail-cover
construction. Only the upper distance and the safe pivot test change. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAWide

section Consts
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) {γ : ℝ}
  (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)

/-- **`YThrF3Cg` at `geo ι`** (it reads `G` only through `cg`). -/
theorem yThrF3C_geog (ι : QPT2Cat.T2Class → QPT2Cat.KRow → PX.FH.BirthRec → Prop) :
    (QPBXTCCertYH.YThrF3Cg Crec) P γ (geo (QXFinal3.F3g Crec P QUConst.qStar) γ ι)
      (QUFin.Csg Crec hγ) 2 (QUFin.βBsg Crec P) (9 / 10)
      (QPGeoFz.uFzg Crec P γ) (QPGeoFz.vFzg Crec P γ)
      (QPGeoFz.KFzg Crec P γ) (QPGeoFz.δFzg Crec P γ) :=
  have h := (QPGeoFz.yThrF3C_fzg (Crec := Crec)) P hγ
  { bt_pos := h.bt_pos, bt_six := h.bt_six, bt_eps := h.bt_eps, dstar_nonneg := h.dstar_nonneg
    delta := h.delta, small_c0 := h.small_c0, cg_ge := h.cg_ge, tag_one := h.tag_one
    u_nonneg := h.u_nonneg, v_nonneg := h.v_nonneg, K_nonneg := h.K_nonneg, δ0_pos := h.δ0_pos
    up_u := h.up_u, up_v := h.up_v, up_K := h.up_K, up_δ := h.up_δ }

end Consts

end QAWide
