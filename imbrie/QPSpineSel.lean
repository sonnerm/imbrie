import imbrie.QPClsWinAsm
import imbrie.QPGeoFzNum
import imbrie.QPMergeSel
import imbrie.QPRun
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCCertP
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPBXTCCertYH
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTCCertY
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QXFinal3

/-! # QPSpineSel · SEL-CERT on `D_c^{gap}` from the repaired classes `clsW` at the frozen geometry

Round 2 of `QA_ROADMAP.md`, item A0′. Log: `QP_SPINE_log.md`. New file; no existing file edited.

The SEL-CERT half of the spine, with the three defects of `QPMergeSel.SelInputsCls` repaired:

* **Classes.** The class inputs are at the repaired classification `QPClsWin.clsW pr zs ps` with
  `pr = prPaper K_A p'` (`ClsInputsW`): `∃ zs ps` with ONE pair of oracles shared by `ClsBudgetsW`, `PivBoxW`,
  `PivSafeW`, `HallSlotsW`; plus `0 ≤ K_A`, `BoxGdR`, and the frozen side statements `ActWinR`, `FootRootR`,
  `TagNodupR` (carried for the budget provers; no step of the assembly reads them). `GradePosR` is discharged
  by `QPClsWin.gradePosR_F3` and the outer budget by `QPClsWin.budOuterW`. `selCertField_clsW` (which consumes
  the typed `LinesPairStmtP`) is NOT used: Y-TRI is `QPBXTCCertYH.yTri_F3C_selY` at `selY kT clsW`, the lines
  are route C's (`QPGeoFz.selCertG_routeCG`, `SelInputsCG` on `domRGap`).
* **Geometry and constants.** Frozen: `dist = distK`, `cg = 1`, `safe = safeK F γ 2` (QPGeoFz), the run
  constants `QUFin.Cs hγ`, `d* = 2`, `β_B = QUFin.βBs P`, `c₀ = 9/10`, `u, v', K, δ₀ = uFz, vFz, KFz, δFz`;
  `YThrF3C` is discharged (`yThrF3C_geoI`, from `QPGeoFz.yThrF3C_fz`), so is `cg ≤ 1`. The lines are in the
  decay form `QPGeoFz.FrozenRowsJD` on `domRGap` at Dan's ledger `ledSp` (closed by `QPGeoFz.ledgOK_dan`,
  conditional on C4a: `CresT ≤ exp(6·10⁷)`), with the gap-factor-2 link `LamGap2`.
* **One `FrozenRowsJG`.** Only `QPGeoFz.FrozenRowsJG` is used (inside `frozenRowsJG_of_D` and
  `selCertG_routeCG`); `QPMerge.FrozenRowsJG` is bridged by `frozenRowsJG_merge_iff : … ↔ … := Iff.rfl`.
* **`G.inert` is one input.** The geometry is `geoI F γ ι = ⟨distK, 1, safeK F γ 2, ι⟩`: everything here is
  proved for EVERY inert predicate `ι`; the spine instantiates `ι = inertSp F γ := inertK F γ 12` (the content
  of `QPGeoFz.geo`; `geoSp_eq_geo : geoSp F γ = geo F γ := rfl`). Switching to a `RingClOff`-based inertness
  changes `inertSp` (or the `ι` passed to `selCertG_spineI`) and nothing else in the proof; the open inputs
  that read `G` (`YInertR`, `PivSafeW`, `HallSlotsW`, `HomRG`, `FrozenRowsJD`) are then read at the new `G`.
* No ghost decision is taken: every statement here is on the real run, as `QPGeoFz` and `QPClsWin` state them.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QPSpine

open QPBXTCCertP QPT2Cat QPBXTCCertYH QPBXTCLink QPBXTCCertY QPBXTCCertYC QPBXTCCls QPClsWin QPGeoFz QXFinal3

/-! ## 1. The geometry with `G.inert` as the one switchable input -/

section Geo
variable (F : RuleFam) (γ : ℝ)

/-- **The frozen geometry with a free inert predicate `ι`**: `dist = distK`, `cg = 1`, `safe = safeK F γ 2`
(`QPGeoFz.geo` with its fourth field replaced by `ι`). -/
def geoI (ι : T2Class → KRow → PX.FH.BirthRec → Prop) : DRGeoP := ⟨distK, 1, safeK F γ 2, ι⟩

/-- **The inert predicate of the spine** (the ONE place to change for a switch to `RingClOff`): today
`QPGeoFz.inertK F γ 12`, guard at least `12 a_{h.t+1}` sites from the row's window. -/
def inertSp : T2Class → KRow → PX.FH.BirthRec → Prop := inertK F γ 12

/-- The spine's geometry. -/
abbrev geoSp : DRGeoP := geoI F γ (inertSp F γ)

/-- **The spine's geometry is `QPGeoFz.geo`** (definitionally). -/
theorem geoSp_eq_geo : geoSp F γ = geo F γ := rfl

theorem geoI_cg (ι : T2Class → KRow → PX.FH.BirthRec → Prop) : (geoI F γ ι).cg = 1 := rfl

end Geo

/-! ## 2. The frozen constants at `geoI` -/

section Consts
variable (P : DisorderLaw) {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)

/-- **`YThrF3C` at `geoI ι` for every `ι`** (it reads `G` only through `cg`; `QPGeoFz.yThrF3C_fz`). -/
theorem yThrF3C_geoI (ι : T2Class → KRow → PX.FH.BirthRec → Prop) :
    YThrF3C P γ (geoI (F3 P QUConst.qStar) γ ι) (QUFin.Cs hγ) 2 (QUFin.βBs P) (9 / 10)
      (uFz P γ) (vFz P γ) (KFz P γ) (δFz P γ) :=
  have h := yThrF3C_fz P hγ
  { bt_pos := h.bt_pos, bt_six := h.bt_six, bt_eps := h.bt_eps, dstar_nonneg := h.dstar_nonneg
    delta := h.delta, small_c0 := h.small_c0, cg_ge := h.cg_ge, tag_one := h.tag_one
    u_nonneg := h.u_nonneg, v_nonneg := h.v_nonneg, K_nonneg := h.K_nonneg, δ0_pos := h.δ0_pos
    up_u := h.up_u, up_v := h.up_v, up_K := h.up_K, up_δ := h.up_δ }

omit hγ in
/-- **The spine's ledger**: Dan's values (`QU_PLAN_INV.md` §8, plan values) at the frozen exponents
`us = 160`, `r = 1 + κ_B`: `lam = κ_B + 108/10⁶`, `A = 96·1813(1 + C_res)/τ₀`, `D̄ = 3/2`. -/
def ledSp (γ : ℝ) : Ledg :=
  ledFz P γ (κFz P + 108 / 10 ^ 6)
    (96 * (1813 * (1 + QPConstEx.CresT)) / QPConstEx.τT P.densityBound) (3 / 2)

/-- **The spine's ledger closes under C4a** (`QPGeoFz.ledgOK_dan`). -/
theorem ledgOK_sp (hC4a : QPConstEx.CresT ≤ Real.exp 60000000) :
    LedgOK (ledSp P γ) (QUFin.Cs hγ) :=
  ledgOK_dan P hγ hC4a

end Consts

/-! ## 3. The open inputs at `F3 P qStar`, `γ` -/

section Inputs
variable (P : DisorderLaw) (γ : ℝ) (G : DRGeoP)

/-- **The class inputs at the repaired classification** (FROZEN, `QP_CLSWIN_log.md` §4): assignment radius
`K_A ≥ 0` and exponent `p'` of `prPaper K_A p'` (`δ = 1/12`, `T₀ = max(1, 192 K_A)`); BOX-IN-GUARD at it; the
side statements `ActWinR`, `FootRootR`, `TagNodupR`; and ONE pair of oracles `zs`, `ps` (zero span, projected
prebirth) at which the five open budgets `ClsBudgetsW`, `PivBoxW`, `PivSafeW` (at `G`) and `HallSlotsW` (at `G`
and the frozen `uFz, vFz, KFz, δFz`) hold. All at `F3 P qStar`, `cut = cutYO … (2/3)`, `k = kT`. -/
def ClsInputsW : Prop :=
  ∃ KA p' : ℝ, 0 ≤ KA ∧
    BoxGdR (F3 P QUConst.qStar) γ (prPaper KA p') ∧
    ActWinR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) ∧
    FootRootR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) ∧
    TagNodupR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) ∧
    ∃ zs ps : ZsO (F3 P QUConst.qStar) γ,
      ClsBudgetsW (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) QPBXY.kT
        (prPaper KA p') zs ps ∧
      PivBoxW (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) QPBXY.kT
        (prPaper KA p') zs ps ∧
      PivSafeW (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) G QPBXY.kT
        (prPaper KA p') zs ps ∧
      HallSlotsW (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) (T3 P QUConst.qStar) G
        QPBXY.kT (prPaper KA p') zs ps (uFz P γ) (vFz P γ) (KFz P γ) (δFz P γ)

/-- **The geometry-level open fields** (FROZEN, `QP_GEOFZ_log.md` §1, §4): one leading-part provider `Λp` with
FREE-COEF, homogeneity on `D_c^{gap}` (`HomRG`) at `G`, the run constants `Cs hγ` and `d* = 2`, the gap-factor-2
link `LamGap2`, and the lines bundle in decay form `FrozenRowsJD` on `D_c^{gap}` at the ledger `Ld`, for every
record of the cut. (`YInertR` is a separate input: `selCertG_spineI`.) -/
def GeoOpenR {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) (Ld : Ledg) : Prop :=
  ∃ Λp : LeadProv,
    AllRec (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) (FreeCoefR Λp) ∧
    AllRec (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (QPGateC.HomRG (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ G (QUFin.Cs hγ) 2 Λp) ∧
    AllRec (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (fun L e _ c => LamGap2 (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ Λp L e c) ∧
    AllRec (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (FrozenRowsJD (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ G Λp (QUFin.Cs hγ) 2 Ld)

end Inputs

/-! ## 4. SEL-CERT on `D_c^{gap}` -/

section Sel
variable (P : DisorderLaw) {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
include hγ

/-- **`YSlotsR` at `selY kT (clsW pr zs ps)` from the class inputs** (`QPClsWin.ySlotsR_clsW`, with
`GradePosR` from `gradePosR_F3` and the outer budget from `budOuterW`). -/
theorem ySlotsR_of_clsInputsW {G : DRGeoP} (h : ClsInputsW P γ G) :
    ∃ cls : YClassR (F3 P QUConst.qStar) γ,
      YSlotsR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) (T3 P QUConst.qStar) G
        (selY (F3 P QUConst.qStar) γ QPBXY.kT cls) (uFz P γ) (vFz P γ) (KFz P γ) (δFz P γ) := by
  obtain ⟨KA, p', hKA, hBox, -, -, -, zs, ps, hBud, hB, hS, hH⟩ := h
  exact ⟨clsW _ γ (prPaper KA p') zs ps,
    ySlotsR_clsW hKA (clsBudgets_of_W hBud) (gradePosR_F3 P QUConst.qStar hγ _) hB hS hBox hH⟩

/-- **Route C's restated inputs at `geoI ι`** from the class inputs, `YInertR`, the geometry-level fields and
a closing ledger. -/
theorem selInputsCG_spineI (ι : T2Class → KRow → PX.FH.BirthRec → Prop) {Ld : Ledg}
    (hL : LedgOK Ld (QUFin.Cs hγ))
    (hC : ClsInputsW P γ (geoI (F3 P QUConst.qStar) γ ι))
    (hI : YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (geoI (F3 P QUConst.qStar) γ ι))
    (hG : GeoOpenR P (geoI (F3 P QUConst.qStar) γ ι) hγ Ld) :
    SelInputsCG P γ := by
  obtain ⟨cls, hS⟩ := ySlotsR_of_clsInputsW P hγ hC
  obtain ⟨Λp, hF, hHom, hLG, hR⟩ := hG
  exact ⟨geoI (F3 P QUConst.qStar) γ ι, QUFin.Cs hγ, 2, QUFin.βBs P, 9 / 10, uFz P γ, vFz P γ, KFz P γ,
    δFz P γ, cls, Λp, le_of_eq (geoI_cg _ γ ι), yThrF3C_geoI P hγ ι, hS, hI, hF, hHom, hLG,
    fun L ω j i t hf pv τ hτ hne keep => frozenRowsJG_of_D hL (hR L ω j i t hf pv τ hτ hne keep)⟩

/-- **SEL-CERT on `D_c^{gap}` at `F3 P qStar`, for EVERY inert predicate `ι`** (route C: Y-TRI at
`selY kT clsW`, lines from the decay bundle on `domRGap`; `QPGeoFz.selCertG_routeCG`). -/
theorem selCertG_spineI (ι : T2Class → KRow → PX.FH.BirthRec → Prop) {Ld : Ledg}
    (hL : LedgOK Ld (QUFin.Cs hγ))
    (hC : ClsInputsW P γ (geoI (F3 P QUConst.qStar) γ ι))
    (hI : YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (geoI (F3 P QUConst.qStar) γ ι))
    (hG : GeoOpenR P (geoI (F3 P QUConst.qStar) γ ι) hγ Ld) :
    QPGateC.SelCertGStmt (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (T3 P QUConst.qStar) QPBXY.kT :=
  selCertG_routeCG P hγ (selInputsCG_spineI P hγ ι hL hC hI hG)

/-- **SEL-CERT at the spine's geometry and ledger**, under C4a. -/
theorem selCertG_spine (hC4a : QPConstEx.CresT ≤ Real.exp 60000000)
    (hC : ClsInputsW P γ (geoSp (F3 P QUConst.qStar) γ))
    (hI : YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (geoSp (F3 P QUConst.qStar) γ))
    (hG : GeoOpenR P (geoSp (F3 P QUConst.qStar) γ) hγ (ledSp P γ)) :
    QPGateC.SelCertGStmt (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (T3 P QUConst.qStar) QPBXY.kT :=
  selCertG_spineI P hγ (inertSp _ γ) (ledgOK_sp P hγ hC4a) hC hI hG

/-- **Bridge to the frozen bundle of `QPGeoFz`**: at the spine's geometry the inputs give
`QPGeoFz.SelInputsFz` (so `QPGeoFz.selCertG_fz` applies as well). -/
theorem selInputsFz_of_spine {Ld : Ledg}
    (hC : ClsInputsW P γ (geoSp (F3 P QUConst.qStar) γ))
    (hI : YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (geoSp (F3 P QUConst.qStar) γ))
    (hG : GeoOpenR P (geoSp (F3 P QUConst.qStar) γ) hγ Ld) :
    SelInputsFz P hγ Ld := by
  obtain ⟨cls, hS⟩ := ySlotsR_of_clsInputsW P hγ hC
  obtain ⟨Λp, hF, hHom, hLG, hR⟩ := hG
  exact ⟨cls, Λp, hS, hI, hF, hHom, hLG, hR⟩

end Sel

/-! ## 5. One `FrozenRowsJG` -/

/-- **The two copies of `FrozenRowsJG` are the same statement** (`QPMerge` and `QPGeoFz`). The spine uses
`QPGeoFz.FrozenRowsJG` only. -/
theorem frozenRowsJG_merge_iff (T : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (Λp : LeadProv)
    (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) :
    QPMerge.FrozenRowsJG T F γ G Λp C dstar L e n c ↔ QPGeoFz.FrozenRowsJG T F γ G Λp C dstar L e n c :=
  Iff.rfl

end QPSpine

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPSpine
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QPBXTCCertP QPT2Cat QPBXTCCertYH QPBXTCLink QPBXTCCertY QPBXTCCertYC QPBXTCCls QPClsWin QPGeoFz QXFinal3
variable (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)

theorem yThrF3C_geoIg (ι : T2Class → KRow → PX.FH.BirthRec → Prop) :
    (YThrF3Cg Crec) P γ (geoI (F3g Crec P QUConst.qStar) γ ι) (QUFin.Csg Crec hγ) 2 (QUFin.βBsg Crec P) (9 / 10)
      (uFzg Crec P γ) (vFzg Crec P γ) (KFzg Crec P γ) (δFzg Crec P γ) :=
  have h := (yThrF3C_fzg (Crec := Crec)) P hγ
  { bt_pos := h.bt_pos, bt_six := h.bt_six, bt_eps := h.bt_eps, dstar_nonneg := h.dstar_nonneg
    delta := h.delta, small_c0 := h.small_c0, cg_ge := h.cg_ge, tag_one := h.tag_one
    u_nonneg := h.u_nonneg, v_nonneg := h.v_nonneg, K_nonneg := h.K_nonneg, δ0_pos := h.δ0_pos
    up_u := h.up_u, up_v := h.up_v, up_K := h.up_K, up_δ := h.up_δ }

end QPSpine
namespace QPSpine
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open QPBXTCCertP QPT2Cat QPBXTCCertYH QPBXTCLink QPBXTCCertY QPBXTCCertYC QPBXTCCls QPClsWin QPGeoFz QXFinal3
variable (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
omit hγ in

def ledSpg (γ : ℝ) : Ledg :=
  (ledFzg Crec) P γ (κFzg Crec P + 108 / 10 ^ 6)
    (96 * (1813 * (1 + QPConstEx.CresT)) / QPConstEx.τT P.densityBound) (3 / 2)

end QPSpine
namespace QPSpine
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open QPBXTCCertP QPT2Cat QPBXTCCertYH QPBXTCLink QPBXTCCertY QPBXTCCertYC QPBXTCCls QPClsWin QPGeoFz QXFinal3
variable (P : DisorderLaw) (γ : ℝ) (G : DRGeoP)

def GeoOpenRg {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) (Ld : Ledg) : Prop :=
  ∃ Λp : LeadProv,
    AllRec (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (FreeCoefR Λp) ∧
    AllRec (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPGateC.HomRG (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ G (QUFin.Csg Crec hγ) 2 Λp) ∧
    AllRec (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (fun L e _ c => LamGap2 (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ Λp L e c) ∧
    AllRec (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (FrozenRowsJD (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ G Λp (QUFin.Csg Crec hγ) 2 Ld)

end QPSpine
