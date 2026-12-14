import imbrie.QPConstExT2
import imbrie.QXFinal

/-! # QPConstExT2Side · package QC4: the assembly's field `t2`

Round QA, package QC4, log `QP_QC4_log.md`. `QXFinal.T2Side P (QXFinal.FX P.densityBound εx)` from
`QPConstExT2`, for every band cut `0 < εx ≤ eIIof ρ_0 Eenc` (`ρ_0 = P.densityBound`), with any
filter parameters `fp` (the Type II gate is `fp.ϑ`; pass T1's `par1` to share the gate) and any
`E_enc ≥ 0`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QPConstEx

open ImbrieModel

/-- **The field `t2` of `QXFinal.Remaining`** for any filter parameters and `E_enc ≥ 0`. -/
def t2SideOf (P : DisorderLaw) (fp : I1FRun.Params) {Eenc : ℝ} (hE : 0 ≤ Eenc) {εx : ℝ}
    (hx0 : 0 < εx) (hx : εx ≤ eIIof P.densityBound Eenc) :
    QXFinal.T2Side P (QXFinal.FX P.densityBound εx) :=
  QXFinal.T2Side.mk_of_legal (T2of P.densityBound fp Eenc) (γ0 := 0)
    (Ecat_T2of P.densityBound fp hE) (kLegal_T2of P.densityBound fp Eenc _ 0)
    (fun _ hγ => rII_band_FX P.densityBound P le_rfl fp Eenc hx0 hx hγ)

/-- `t2SideOf` at a constant record (QRPC). -/
def t2SideOfg {C : QRPC.ConstRec} [QRPC.Adm C] (P : DisorderLaw) (fp : I1FRun.Params) {Eenc : ℝ}
    (hE : 0 ≤ Eenc) {εx : ℝ} (hx0 : 0 < εx) (hx : εx ≤ eIIofg C P.densityBound Eenc) :
    QXFinal.T2Side P (QXFinal.FX P.densityBound εx) :=
  QXFinal.T2Side.mk_of_legal (T2ofg C P.densityBound fp Eenc) (γ0 := 0)
    (Ecat_T2ofg C P.densityBound fp hE) (kLegal_T2ofg C P.densityBound fp Eenc _ 0)
    (fun _ hγ => rII_band_FXg P.densityBound P le_rfl fp Eenc hx0 hx hγ)

end QPConstEx
