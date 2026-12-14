import imbrie.QRNVSel
import imbrie.QPRun
import imbrie.QXFinal3
import imbrie.QPSpineSel
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCCertP
import imbrie.QPGeoFzRows
import imbrie.QPGeoFzNum
import imbrie.QPT2CatCode
import imbrie.QPBXTCCertY
import imbrie.QPBXTCCertYC
import imbrie.QPPiv9bSpine
import imbrie.QPBXTCCertYH

/-! # QRYS · `YInertSel` threaded into the SEL-CERT half of the spine

Round of 2026-12-09, prefix `QRYS`. Log: `QR_YS_log.md`.

`InertSelW P γ G` is the weaker form of `YInertR … G` that the spine needs: the selected-keep inertness
`QRNV.YInertSel` at `selY kT cls`, for every Y class `cls` at which `YSlotsR` holds at the frozen constants
(the class that the proof reads is `clsW …` from the class package, which is existential inside
`ClsInputsW` / `ClsInputsE`, so the hypothesis is stated for every class that meets the slot guard).
`inertSelW_of_R` shows `YInertR → InertSelW` (it is weaker).

Core: `selCertG_routeCGS` (route C with `YInertSel`), `selCertG_spineIS`, `selCertG_spineIES`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QXFinal3 QPSpine QPBXTCLink QPBXTCCertP QPGeoFz QPT2Cat
  QPBXTCCertY QPBXTCCertYC QPPiv9b QPBXTCCertYH

namespace QRYS

section Core
variable (P : DisorderLaw)

/-- **The weaker inertness hypothesis.** `YInertSel` at the selection rule `selY kT cls`, for every class
`cls` whose `YSlotsR` holds at the frozen constants. -/
def InertSelW (γ : ℝ) (G : DRGeoP) : Prop :=
  ∀ cls : YClassR (F3 P QUConst.qStar) γ,
    YSlotsR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) (T3 P QUConst.qStar) G
      (selY (F3 P QUConst.qStar) γ QPBXY.kT cls) (uFz P γ) (vFz P γ) (KFz P γ) (δFz P γ) →
    QRNV.YInertSel (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) G
      (selY (F3 P QUConst.qStar) γ QPBXY.kT cls)

variable {P}

/-- `YInertR` gives `InertSelW`. -/
theorem inertSelW_of_R {γ : ℝ} {G : DRGeoP}
    (h : YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) G) : InertSelW P γ G :=
  fun _ _ => QRNV.yInertSel_of_R _ h

variable (P)

/-- `SelInputsCG` with `YInertSel` at the class's selection rule in place of `YInertR`. -/
def SelInputsCGS (γ : ℝ) : Prop :=
  ∃ (G : DRGeoP) (C : I1BRun.Consts) (dstar βB c0 u v' K δ0 : ℝ)
    (cls : YClassR (F3 P QUConst.qStar) γ) (Λp : LeadProv),
    G.cg ≤ 1 ∧
    YThrF3C P γ G C dstar βB c0 u v' K δ0 ∧
    YSlotsR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (T3 P QUConst.qStar) G (selY (F3 P QUConst.qStar) γ QPBXY.kT cls) u v' K δ0 ∧
    QRNV.YInertSel (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) G
      (selY (F3 P QUConst.qStar) γ QPBXY.kT cls) ∧
    AllRec (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) (FreeCoefR Λp) ∧
    AllRec (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (QPGateC.HomRG (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ G C dstar Λp) ∧
    AllRec (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (fun L e _ c => LamGap2 (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ Λp L e c) ∧
    AllRec (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (QPGeoFz.FrozenRowsJG (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ G Λp C dstar)

/-- **Route (C) SEL-CERT from the bundle with `YInertSel`** (`selCertG_routeCG` with `yTri_F3C_selYS`). -/
theorem selCertG_routeCGS {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) (h : SelInputsCGS P γ) :
    QPGateC.SelCertGStmt (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (T3 P QUConst.qStar) QPBXY.kT := by
  obtain ⟨G, C, dstar, βB, c0, u, v', K, δ0, cls, Λp, hcg, hT, hS, hI, hF, hH, hLG, hR⟩ := h
  refine selCertG_F3J' P hγ (QRNV.yTri_F3C_selYS P hγ hT cls hS hI) ?_
  refine linesJointGP_of_rowsG rfl hF (fun L ω j i t hf pv τ hτ hne keep => ?_) hR
  exact coreLeadRG_of_gap2 hcg (κB_T3_eq_bp P QUConst.qStar γ) (QXFinal.eps_X hγ).1.le
    (hH L ω j i t hf pv τ hτ hne keep) (hLG L ω j i t hf pv τ hτ hne keep)

variable {P} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
include hγ

/-- `QPSpine.selInputsCG_spineI` with `InertSelW`. -/
theorem selInputsCGS_spineI (ι : T2Class → KRow → PX.FH.BirthRec → Prop) {Ld : Ledg}
    (hL : LedgOK Ld (QUFin.Cs hγ))
    (hC : ClsInputsW P γ (geoI (F3 P QUConst.qStar) γ ι))
    (hI : InertSelW P γ (geoI (F3 P QUConst.qStar) γ ι))
    (hG : GeoOpenR P (geoI (F3 P QUConst.qStar) γ ι) hγ Ld) :
    SelInputsCGS P γ := by
  obtain ⟨cls, hS⟩ := ySlotsR_of_clsInputsW P hγ hC
  obtain ⟨Λp, hF, hHom, hLG, hR⟩ := hG
  exact ⟨geoI (F3 P QUConst.qStar) γ ι, QUFin.Cs hγ, 2, QUFin.βBs P, 9 / 10, uFz P γ, vFz P γ, KFz P γ,
    δFz P γ, cls, Λp, le_of_eq (geoI_cg _ γ ι), yThrF3C_geoI P hγ ι, hS, hI cls hS, hF, hHom, hLG,
    fun L ω j i t hf pv τ hτ hne keep => frozenRowsJG_of_D hL (hR L ω j i t hf pv τ hτ hne keep)⟩

/-- `QPSpine.selCertG_spineI` with `InertSelW`. -/
theorem selCertG_spineIS (ι : T2Class → KRow → PX.FH.BirthRec → Prop) {Ld : Ledg}
    (hL : LedgOK Ld (QUFin.Cs hγ))
    (hC : ClsInputsW P γ (geoI (F3 P QUConst.qStar) γ ι))
    (hI : InertSelW P γ (geoI (F3 P QUConst.qStar) γ ι))
    (hG : GeoOpenR P (geoI (F3 P QUConst.qStar) γ ι) hγ Ld) :
    QPGateC.SelCertGStmt (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (T3 P QUConst.qStar) QPBXY.kT :=
  selCertG_routeCGS P hγ (selInputsCGS_spineI hγ ι hL hC hI hG)

/-- `QPPiv9b.selInputsCG_spineIE` with `InertSelW`. -/
theorem selInputsCGS_spineIE (ι : T2Class → KRow → PX.FH.BirthRec → Prop) {Ld : Ledg}
    (hL : LedgOK Ld (QUFin.Cs hγ))
    (hC : ClsInputsE P γ (geoI (F3 P QUConst.qStar) γ ι))
    (hI : InertSelW P γ (geoI (F3 P QUConst.qStar) γ ι))
    (hG : GeoOpenR P (geoI (F3 P QUConst.qStar) γ ι) hγ Ld) :
    SelInputsCGS P γ := by
  obtain ⟨cls, hS⟩ := ySlotsR_of_clsInputsE P hγ hC
  obtain ⟨Λp, hF, hHom, hLG, hR⟩ := hG
  exact ⟨geoI (F3 P QUConst.qStar) γ ι, QUFin.Cs hγ, 2, QUFin.βBs P, 9 / 10, uFz P γ, vFz P γ, KFz P γ,
    δFz P γ, cls, Λp, le_of_eq (geoI_cg _ γ ι), yThrF3C_geoI P hγ ι, hS, hI cls hS, hF, hHom, hLG,
    fun L ω j i t hf pv τ hτ hne keep => frozenRowsJG_of_D hL (hR L ω j i t hf pv τ hτ hne keep)⟩

/-- `QPPiv9b.selCertG_spineIE` with `InertSelW`. -/
theorem selCertG_spineIES (ι : T2Class → KRow → PX.FH.BirthRec → Prop) {Ld : Ledg}
    (hL : LedgOK Ld (QUFin.Cs hγ))
    (hC : ClsInputsE P γ (geoI (F3 P QUConst.qStar) γ ι))
    (hI : InertSelW P γ (geoI (F3 P QUConst.qStar) γ ι))
    (hG : GeoOpenR P (geoI (F3 P QUConst.qStar) γ ι) hγ Ld) :
    QPGateC.SelCertGStmt (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (T3 P QUConst.qStar) QPBXY.kT :=
  selCertG_routeCGS P hγ (selInputsCGS_spineIE hγ ι hL hC hI hG)

end Core

end QRYS

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QRYS
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
variable (P : DisorderLaw)

def InertSelWg (γ : ℝ) (G : DRGeoP) : Prop :=
  ∀ cls : YClassR (F3g Crec P QUConst.qStar) γ,
    YSlotsR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (T3g Crec P QUConst.qStar) G
      (selY (F3g Crec P QUConst.qStar) γ (QPBXY.kTg Crec) cls) (uFzg Crec P γ) (vFzg Crec P γ) (KFzg Crec P γ) (δFzg Crec P γ) →
    QRNV.YInertSel (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) G
      (selY (F3g Crec P QUConst.qStar) γ (QPBXY.kTg Crec) cls)

end QRYS
namespace QRYS
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
variable (P : DisorderLaw)
variable {P}
variable (P)

def SelInputsCGSg (γ : ℝ) : Prop :=
  ∃ (G : DRGeoP) (C : I1BRun.Consts) (dstar βB c0 u v' K δ0 : ℝ)
    (cls : YClassR (F3g Crec P QUConst.qStar) γ) (Λp : LeadProv),
    G.cg ≤ 1 ∧
    (YThrF3Cg Crec) P γ G C dstar βB c0 u v' K δ0 ∧
    YSlotsR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (T3g Crec P QUConst.qStar) G (selY (F3g Crec P QUConst.qStar) γ (QPBXY.kTg Crec) cls) u v' K δ0 ∧
    QRNV.YInertSel (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) G
      (selY (F3g Crec P QUConst.qStar) γ (QPBXY.kTg Crec) cls) ∧
    AllRec (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (FreeCoefR Λp) ∧
    AllRec (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPGateC.HomRG (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ G C dstar Λp) ∧
    AllRec (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (fun L e _ c => LamGap2 (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ Λp L e c) ∧
    AllRec (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPGeoFz.FrozenRowsJG (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ G Λp C dstar)

end QRYS
namespace QRYS
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (P : DisorderLaw)
variable {P}
variable (P)

theorem selCertG_routeCGSg {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) (h : (SelInputsCGSg Crec) P γ) :
    QPGateC.SelCertGStmt (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (T3g Crec P QUConst.qStar) (QPBXY.kTg Crec) := by
  obtain ⟨G, C, dstar, βB, c0, u, v', K, δ0, cls, Λp, hcg, hT, hS, hI, hF, hH, hLG, hR⟩ := h
  refine selCertG_F3J'g P hγ (QRNV.yTri_F3C_selYSg P hγ hT cls hS hI) ?_
  refine linesJointGP_of_rowsG rfl hF (fun L ω j i t hf pv τ hτ hne keep => ?_) hR
  exact coreLeadRG_of_gap2 hcg (κB_T3_eq_bpg (Crec := Crec) P QUConst.qStar γ) (QXFinal.eps_X hγ).1.le
    (hH L ω j i t hf pv τ hτ hne keep) (hLG L ω j i t hf pv τ hτ hne keep)

end QRYS
namespace QRYS
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (P : DisorderLaw)
variable {P}
variable (P)
variable {P} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
include hγ

theorem selInputsCGS_spineIEg (ι : T2Class → KRow → PX.FH.BirthRec → Prop) {Ld : Ledg}
    (hL : LedgOK Ld (QUFin.Csg Crec hγ))
    (hC : (ClsInputsEg Crec) P γ (geoI (F3g Crec P QUConst.qStar) γ ι))
    (hI : (InertSelWg Crec) P γ (geoI (F3g Crec P QUConst.qStar) γ ι))
    (hG : (GeoOpenRg Crec) P (geoI (F3g Crec P QUConst.qStar) γ ι) hγ Ld) :
    (SelInputsCGSg Crec) P γ := by
  obtain ⟨cls, hS⟩ := ySlotsR_of_clsInputsEg P hγ hC
  obtain ⟨Λp, hF, hHom, hLG, hR⟩ := hG
  exact ⟨geoI (F3g Crec P QUConst.qStar) γ ι, (QUFin.Csg Crec) hγ, 2, (QUFin.βBsg Crec) P, 9 / 10, (uFzg Crec) P γ, (vFzg Crec) P γ, (KFzg Crec) P γ,
    (δFzg Crec) P γ, cls, Λp, le_of_eq (geoI_cg _ γ ι), (yThrF3C_geoIg (Crec := Crec)) P hγ ι, hS, hI cls hS, hF, hHom, hLG,
    fun L ω j i t hf pv τ hτ hne keep => frozenRowsJG_of_D hL (hR L ω j i t hf pv τ hτ hne keep)⟩

theorem selCertG_spineIESg (ι : T2Class → KRow → PX.FH.BirthRec → Prop) {Ld : Ledg}
    (hL : LedgOK Ld (QUFin.Csg Crec hγ))
    (hC : (ClsInputsEg Crec) P γ (geoI (F3g Crec P QUConst.qStar) γ ι))
    (hI : (InertSelWg Crec) P γ (geoI (F3g Crec P QUConst.qStar) γ ι))
    (hG : (GeoOpenRg Crec) P (geoI (F3g Crec P QUConst.qStar) γ ι) hγ Ld) :
    QPGateC.SelCertGStmt (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (T3g Crec P QUConst.qStar) (QPBXY.kTg Crec) :=
  selCertG_routeCGSg P hγ (selInputsCGS_spineIEg hγ ι hL hC hI hG)

end QRYS
