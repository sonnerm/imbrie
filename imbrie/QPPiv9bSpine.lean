import imbrie.QPPiv9aRep
import imbrie.QPCodexLedgerF3
import imbrie.QPMergeTop
import imbrie.QPCodexClassInputs
import imbrie.QPCodexSpine
import imbrie.QPRun
import imbrie.QXFinal3
import imbrie.QPSpineSel
import imbrie.QPBXTCLinkF3
import imbrie.QPBXEncGRun
import imbrie.QPBXEncGNowB
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPGeoFzNum
import imbrie.QPGeoFzRows
import imbrie.QPT2CatCode
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCCertY
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPClsWinAsm
import imbrie.QUY2Erase

/-! # QPPiv9bSpine · the spine with the repaired pivot statement `PivSafeE`

Round-2 follow-up of M8a (2026-12-08). Log: `QP_PIV9B_log.md`. New file; no existing file edited.

* `ClsInputsE P γ G`: the reduced class package of `QPCodex.clsInputsW_iff_remaining` with `PivSafeW` replaced
  by `QPPiv9a.PivSafeE` and `BoxGdR` by `QPPiv9a.BoxGdRU` (the two inputs `QPPiv9a.clsCompleteW_ofE` uses);
  `FootRootR` and `PivBoxW` are not carried (discharged on F3 by the other team; `clsCompleteW_ofE` does not
  read `PivBoxW`).
* `ySlotsR_of_clsInputsE` … `selCertG_spineIE`: the SEL-CERT half of `QPSpine` re-run from `ClsInputsE`.
  `ClsInputsW` is consumed in `QPSpine.ySlotsR_of_clsInputsW` only, through `ClsCompleteW`
  (`QPClsWin.ySlotsR_clsW = ySlotsR_of_completeW ∘ clsCompleteW_of`); here `clsCompleteW_ofE` takes its place.
* `qaStatement_spineIE`, `qaStatement_spineE`, `qaStatement_spineQCE`: `QPCodex.qaStatement_spineI`,
  `_spine`, `_spineQC` with `hCls : ClsInputsW …` replaced by `hCls : ClsInputsE …` and nothing else changed.
* `clsInputsE_of_W`: the old package implies the new one on F3 (so the new spine is a strengthening).
* Cheap oracle: `clsInputsE_psTrue_pivot` — at `ps := True` the pivot field `PivSafeE` holds for every
  geometry, exactly as `PivSafeW` does (`QPPiv9a.pivSafeW_psTrue`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QXFinal3 QPSpine
open QPBXTCLink QPBXEncGRun QPBXEncGNowB QPBXTCCertP QPMerge QPGeoFz QPT2Cat
  QPBXTCStop QPBXTCCertY QPBXTCCertYC QPBXTCCls QPClsWin QPPiv9a QUY2Erase

namespace QPPiv9b

/-! ## 1. The repaired class package -/

section Inputs
variable (P : DisorderLaw) (γ : ℝ) (G : DRGeoP)

/-- **The class inputs with the repaired pivot statement**: the reduced package of
`QPCodex.clsInputsW_iff_remaining` with `PivSafeW ↦ PivSafeE` and `BoxGdR ↦ BoxGdRU`. -/
def ClsInputsE : Prop :=
  ∃ KA p' : ℝ, 0 ≤ KA ∧
    BoxGdRU (F3 P QUConst.qStar) γ (prPaper KA p') ∧
    ActWinR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) ∧
    TagNodupR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) ∧
    ∃ zs ps : ZsO (F3 P QUConst.qStar) γ,
      ClsBudgetsW (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) QPBXY.kT
        (prPaper KA p') zs ps ∧
      PivSafeE (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) G QPBXY.kT
        (prPaper KA p') zs ps ∧
      HallSlotsW (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) (T3 P QUConst.qStar) G
        QPBXY.kT (prPaper KA p') zs ps (uFz P γ) (vFz P γ) (KFz P γ) (δFz P γ)

end Inputs

/-- **The old package implies the new one** on the F3 range. -/
theorem clsInputsE_of_W {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) {G : DRGeoP}
    (h : ClsInputsW P γ G) : ClsInputsE P γ G := by
  obtain ⟨KA, p', hK, hb, ha, ht, zs, ps, hc, hs, hh⟩ := (QPCodex.clsInputsW_iff_remaining hγ G).mp h
  exact ⟨KA, p', hK, boxGdRU_of_boxGdR hb, ha, ht, zs, ps, hc, pivSafeE_of_pivSafeW hs, hh⟩

/-- **The cheap oracle erases the pivot field of `ClsInputsE` as well**: at `ps := True`, `PivSafeE` holds for
every geometry, cut, constants, parameters and `zs` (every non-root node is classified prebirth; the root is
outer). -/
theorem pivSafeE_psTrue {F : RuleFam} {γ : ℝ} {cut : CutFam F γ} {k : YConsts} {pr : ClsPar}
    (G : DRGeoP) (zs : ZsO F γ) : PivSafeE F γ cut G k pr zs (fun _ _ _ _ _ _ _ => True) :=
  pivSafeE_of_pivSafeW (pivSafeW_psTrue G zs)

/-! ## 2. SEL-CERT from `ClsInputsE` -/

section Sel
variable (P : DisorderLaw) {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
include hγ

/-- **`YSlotsR` from the repaired class inputs** (`clsCompleteW_ofE` in place of `clsCompleteW_of`). -/
theorem ySlotsR_of_clsInputsE {G : DRGeoP} (h : ClsInputsE P γ G) :
    ∃ cls : YClassR (F3 P QUConst.qStar) γ,
      YSlotsR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) (T3 P QUConst.qStar) G
        (selY (F3 P QUConst.qStar) γ QPBXY.kT cls) (uFz P γ) (vFz P γ) (KFz P γ) (δFz P γ) := by
  obtain ⟨KA, p', hKA, hBox, -, -, zs, ps, hBud, hS, hH⟩ := h
  exact ⟨clsW _ γ (prPaper KA p') zs ps,
    ySlotsR_of_completeW (clsBudgets_of_W hBud) (gradePosR_F3 P QUConst.qStar hγ _)
      (clsCompleteW_ofE hγ hKA hBox hS) hH⟩

/-- Route C's inputs at `geoI ι` from `ClsInputsE` (as `QPSpine.selInputsCG_spineI`). -/
theorem selInputsCG_spineIE (ι : T2Class → KRow → PX.FH.BirthRec → Prop) {Ld : Ledg}
    (hL : LedgOK Ld (QUFin.Cs hγ))
    (hC : ClsInputsE P γ (geoI (F3 P QUConst.qStar) γ ι))
    (hI : YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (geoI (F3 P QUConst.qStar) γ ι))
    (hG : GeoOpenR P (geoI (F3 P QUConst.qStar) γ ι) hγ Ld) :
    SelInputsCG P γ := by
  obtain ⟨cls, hS⟩ := ySlotsR_of_clsInputsE P hγ hC
  obtain ⟨Λp, hF, hHom, hLG, hR⟩ := hG
  exact ⟨geoI (F3 P QUConst.qStar) γ ι, QUFin.Cs hγ, 2, QUFin.βBs P, 9 / 10, uFz P γ, vFz P γ, KFz P γ,
    δFz P γ, cls, Λp, le_of_eq (geoI_cg _ γ ι), yThrF3C_geoI P hγ ι, hS, hI, hF, hHom, hLG,
    fun L ω j i t hf pv τ hτ hne keep => frozenRowsJG_of_D hL (hR L ω j i t hf pv τ hτ hne keep)⟩

/-- SEL-CERT on `D_c^{gap}` from `ClsInputsE`, for every inert predicate `ι`. -/
theorem selCertG_spineIE (ι : T2Class → KRow → PX.FH.BirthRec → Prop) {Ld : Ledg}
    (hL : LedgOK Ld (QUFin.Cs hγ))
    (hC : ClsInputsE P γ (geoI (F3 P QUConst.qStar) γ ι))
    (hI : YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (geoI (F3 P QUConst.qStar) γ ι))
    (hG : GeoOpenR P (geoI (F3 P QUConst.qStar) γ ι) hγ Ld) :
    QPGateC.SelCertGStmt (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (T3 P QUConst.qStar) QPBXY.kT :=
  selCertG_routeCG P hγ (selInputsCG_spineIE P hγ ι hL hC hI hG)

end Sel

/-! ## 3. The three spines -/

/-- **`QPCodex.qaStatement_spineI` with `ClsInputsE` in place of `ClsInputsW`.** -/
theorem qaStatement_spineIE (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    {Kc Kf Kw : ℝ} (hKc : Kc ≤ 19245 / 8) (hKf : Kf ≤ 49849 / 2) (hKw : Kw ≤ 35000)
    (hCS : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ConjSum2Stmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kc)
    (hBR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      BitsRunGStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      LabRunAllF2 (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) Kw)
    (hCls : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ClsInputsE P γ (geoI (F3 P QUConst.qStar) γ (ι γ)))
    (hI : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
        (geoI (F3 P QUConst.qStar) γ (ι γ)))
    (hGeo : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ),
      GeoOpenR P (geoI (F3 P QUConst.qStar) γ (ι γ)) hγ (ledSp P γ))
    (hD : QPGateC.DanFieldsQ P) : QAStatement P := by
  obtain ⟨hO, hB, hW⟩ := (QUConst.condQ_qStar P).flow_eq
  refine QPMerge.qaStatement_merge_q P QUConst.qStar (QUConst.condQ_qStar P).S_pos
    QPMRStar.parBorel_qStar (QUConst.condQ_qStar P).flow_nonneg (QUConst.condQ_qStar P).asm_row
    ?_ ?_ ?_ hCS hBR hLR
    (fun γ hγ => selCertG_spineIE P hγ (ι γ) (QPCodex.ledgOK_sp P hγ) (hCls γ hγ) (hI γ hγ) (hGeo γ hγ))
    (QPMerge.danFieldsAt_qStar hD)
  · rw [hO]; linarith
  · rw [hB]; linarith
  · rw [hW]; linarith

/-- **`QPCodex.qaStatement_spine` with `ClsInputsE` in place of `ClsInputsW`** (frozen geometry `geoSp`). -/
theorem qaStatement_spineE (P : DisorderLaw) {Kc Kf Kw : ℝ}
    (hKc : Kc ≤ 19245 / 8) (hKf : Kf ≤ 49849 / 2) (hKw : Kw ≤ 35000)
    (hCS : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ConjSum2Stmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kc)
    (hBR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      BitsRunGStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      LabRunAllF2 (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) Kw)
    (hCls : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ClsInputsE P γ (geoSp (F3 P QUConst.qStar) γ))
    (hI : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
        (geoSp (F3 P QUConst.qStar) γ))
    (hGeo : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ),
      GeoOpenR P (geoSp (F3 P QUConst.qStar) γ) hγ (ledSp P γ))
    (hD : QPGateC.DanFieldsQ P) : ImbrieModel.QAStatement P :=
  qaStatement_spineIE P (fun γ => inertSp (F3 P QUConst.qStar) γ)
    hKc hKf hKw hCS hBR hLR hCls hI hGeo hD

/-- **`QPCodex.qaStatement_spineQC` with `ClsInputsE` in place of `ClsInputsW`.** -/
theorem qaStatement_spineQCE (P : DisorderLaw) {Kc Kf Kw : ℝ}
    (hKc : Kc ≤ 19245 / 8) (hKf : Kf ≤ 49849 / 2) (hKw : Kw ≤ 35000)
    (hCS : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ConjSum2Stmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kc)
    (hBR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      BitsRunGStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      LabRunAllF2 (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) Kw)
    (hCls : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ClsInputsE P γ (geoSp (F3 P QUConst.qStar) γ))
    (hI : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
        (geoSp (F3 P QUConst.qStar) γ))
    (hGeo : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ),
      GeoOpenR P (geoSp (F3 P QUConst.qStar) γ) hγ (ledSp P γ))
    (hD : DanFieldsQC P) : ImbrieModel.QAStatement P :=
  qaStatement_spineE P hKc hKf hKw hCS hBR hLR hCls hI hGeo (danFieldsQ_of_QC hD)

/-! ## 4. The spine types -/

/-- **The type of the frozen-geometry spine as a function of the class package `C`.** -/
def SpineT (C : DisorderLaw → ℝ → DRGeoP → Prop) : Prop :=
  ∀ P : DisorderLaw, ∀ {Kc Kf Kw : ℝ}, Kc ≤ 19245 / 8 → Kf ≤ 49849 / 2 → Kw ≤ 35000 →
    (∀ γ, (F3 P QUConst.qStar).InRange γ → ConjSum2Stmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kc) →
    (∀ γ, (F3 P QUConst.qStar).InRange γ → BitsRunGStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf) →
    (∀ γ, (F3 P QUConst.qStar).InRange γ →
      LabRunAllF2 (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) Kw) →
    (∀ γ, (F3 P QUConst.qStar).InRange γ → C P γ (geoSp (F3 P QUConst.qStar) γ)) →
    (∀ γ, (F3 P QUConst.qStar).InRange γ →
      YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) (geoSp (F3 P QUConst.qStar) γ)) →
    (∀ γ (hγ : (F3 P QUConst.qStar).InRange γ), GeoOpenR P (geoSp (F3 P QUConst.qStar) γ) hγ (ledSp P γ)) →
    QPGateC.DanFieldsQ P → ImbrieModel.QAStatement P

/-- **The hypothesis lists agree literally**: `QPCodex.qaStatement_spine` has type `SpineT ClsInputsW` and
`qaStatement_spineE` has type `SpineT ClsInputsE`, both by `rfl`. -/
theorem spine_types :
    type_of% @QPCodex.qaStatement_spine = SpineT ClsInputsW ∧
      type_of% @qaStatement_spineE = SpineT ClsInputsE := ⟨rfl, rfl⟩

end QPPiv9b

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPPiv9b
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
variable (P : DisorderLaw) (γ : ℝ) (G : DRGeoP)

def ClsInputsEg : Prop :=
  ∃ KA p' : ℝ, 0 ≤ KA ∧
    BoxGdRU (F3g Crec P QUConst.qStar) γ (prPaper KA p') ∧
    ActWinR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) ∧
    TagNodupR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) ∧
    ∃ zs ps : ZsO (F3g Crec P QUConst.qStar) γ,
      ClsBudgetsW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QPBXY.kTg Crec)
        (prPaper KA p') zs ps ∧
      PivSafeE (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) G (QPBXY.kTg Crec)
        (prPaper KA p') zs ps ∧
      HallSlotsW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (T3g Crec P QUConst.qStar) G
        (QPBXY.kTg Crec) (prPaper KA p') zs ps (uFzg Crec P γ) (vFzg Crec P γ) (KFzg Crec P γ) (δFzg Crec P γ)

end QPPiv9b
namespace QPPiv9b
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
include hγ

theorem ySlotsR_of_clsInputsEg {G : DRGeoP} (h : (ClsInputsEg Crec) P γ G) :
    ∃ cls : YClassR (F3g Crec P QUConst.qStar) γ,
      YSlotsR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (T3g Crec P QUConst.qStar) G
        (selY (F3g Crec P QUConst.qStar) γ (QPBXY.kTg Crec) cls) (uFzg Crec P γ) (vFzg Crec P γ) (KFzg Crec P γ) (δFzg Crec P γ) := by
  obtain ⟨KA, p', hKA, hBox, -, -, zs, ps, hBud, hS, hH⟩ := h
  exact ⟨clsW _ γ (prPaper KA p') zs ps,
    ySlotsR_of_completeW (clsBudgets_of_W hBud) (gradePosR_F3g P QUConst.qStar hγ _)
      (clsCompleteW_ofEg hγ hKA hBox hS) hH⟩

end QPPiv9b
