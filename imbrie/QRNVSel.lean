import imbrie.QPBXTCCertYH
import imbrie.QPRun
import imbrie.QXFinal3
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTCCertP
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertY
import imbrie.QPBXTCCertYC
import imbrie.QUY2Erase

/-! # QRNVSel · `YInertR` asks more than Y-TRI uses: the selected-keep restatement

Round of 2026-12-09, prefix `QRNV`. Log: `QR_NV_log.md`.

`QPBXTCCertP.YInertR` is quantified over EVERY selection `keep` (including keep-all, which erases
nothing) and over every term, also those with `lEvalC τ = 0`. Its only consumer is
`yTriStmtP_of_ladder` (through `yTriStmtP_of_parts`, `yTri_F3C`, `yTri_F3C_selY`), which reads it at ONE
selection: the keep of the selection rule `sel` that also gives `YCertR` and `YSlotsR`, and only at terms
with `lEvalC τ ≠ 0`. So Y can never meet `YInertR` by deleting a row (the remedy that `QP_GHE_log.md`
task 3 recommends for rows chained to a ring guard): the row stays in the keep-all record.

* `YInertSel sel`: the inertness at the keep `sel L ω j i t τ`, at nonzero terms only.
* `yInertSel_of_R`: `YInertR → YInertSel sel` for every `sel` (so the restatement is weaker).
* `yTriStmtP_of_partsS`: `yTriStmtP_of_parts` with `YInertSel sel` in place of `YInertR`.
* `yTri_F3C_selYS`: `yTri_F3C_selY` (the spine's instance, `sel = selY kT cls`) with `YInertSel`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QXFinal3
open QPBXTCLink QPBXTCCertP QPT2Cat QPT2Cover QPT2Code QPBXTC QPBXTCStop
  QPBXTCCert QPBXTCCertY QPBXTCCertYC QUY2Erase CLEx

namespace QRNV

section Gen
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (G : DRGeoP)

/-- **Y-INERT at the selected keep** (minimal restatement of `YInertR`): at every nonzero surviving term
of a capped shell, the non-`BoxOK` births of the local history are `G.inert` for every row of the record
of the selection `sel` that is born after them. -/
def YInertSel (sel : SelRule F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ h ∈ (recC F γ L ω j i (fun _ => true) (sel L ω j i t τ) τ).rows,
          ∀ b ∈ locHist F γ L ω j (key F γ ω L j i), b.k < h.t →
            ¬ QUBxRowsRef.BoxOK F γ L ω j (key F γ ω L j i) b →
              G.inert (recC F γ L ω j i (fun _ => true) (sel L ω j i t τ) τ) h b

variable {F γ cut G}

/-- `YInertR` gives the restatement at every selection rule. -/
theorem yInertSel_of_R (sel : SelRule F γ) (h : YInertR F γ cut G) : YInertSel F γ cut G sel :=
  fun L ω j i t hf τ hτ _ => h L ω j i t hf τ hτ (sel L ω j i t τ)

/-- **Y-TRI from its parts with the selected-keep inertness.** -/
theorem yTriStmtP_of_partsS {T2 : T2Par} {k : YConsts} {C : I1BRun.Consts} {dstar cg : ℝ}
    (N : KCNum T2 F γ C dstar cg) (hcg : G.cg = cg) (sel : SelRule F γ) (hY : YCertR F γ cut k sel)
    (hS : YSlotsR F γ cut T2 G sel N.u N.v' N.K N.δ0) (hI : YInertSel F γ cut G sel) :
    YTriStmtP F γ cut T2 k G C dstar := by
  intro L ω j i t
  refine ⟨fun _ => true, fun hf τ hτ hne => ?_⟩
  obtain ⟨S, hD⟩ := hS L ω j i t hf τ hτ hne
  have hG : GoodS T2 F γ G C dstar L (key F γ ω L j i) (grade F γ ω L j i)
      (recC F γ L ω j i (fun _ => true) (sel L ω j i t τ) τ) := ⟨S.ofKC N hcg hD⟩
  obtain ⟨P, hP'⟩ := yPlanR_goodS F γ T2 G C dstar L _ _ _ hG
  exact ⟨sel L ω j i t τ, hY L ω j i t hf τ hτ hne, P, hP',
    readCov_of_pivCov G (pivCov_true L ω j i) (hI L ω j i t hf τ hτ hne)⟩

end Gen

/-- **The spine's Y-TRI instance with the selected-keep inertness** (`yTri_F3C_selY` with
`YInertSel … (selY kT cls)` in place of `YInertR`). -/
theorem yTri_F3C_selYS (P : DisorderLaw) {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
    {G : DRGeoP} {C : I1BRun.Consts} {dstar βB c0 u v' K δ0 : ℝ}
    (hT : QPBXTCCertYH.YThrF3C P γ G C dstar βB c0 u v' K δ0) (cls : YClassR (F3 P QUConst.qStar) γ)
    (hS : YSlotsR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) (T3 P QUConst.qStar) G
      (selY (F3 P QUConst.qStar) γ QPBXY.kT cls) u v' K δ0)
    (hI : YInertSel (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) G
      (selY (F3 P QUConst.qStar) γ QPBXY.kT cls)) :
    YTriStmtP (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) (T3 P QUConst.qStar)
      QPBXY.kT G C dstar :=
  yTriStmtP_of_partsS
    (QPBXTCCertYH.kcNum_T3C hγ (cg := G.cg) u v' K δ0 hT.bt_pos
      (drConsts_T3 P hγ hT.bt_pos hT.bt_six hT.bt_eps hT.dstar_nonneg hT.delta) hT.small_c0
      hT.cg_ge hT.tag_one hT.u_nonneg hT.v_nonneg hT.K_nonneg hT.δ0_pos hT.up_u hT.up_v hT.up_K hT.up_δ)
    rfl _ (yCertR_selY_F3 P γ cls) hS hI

end QRNV

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QRNV
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem yTri_F3C_selYSg (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    {G : DRGeoP} {C : I1BRun.Consts} {dstar βB c0 u v' K δ0 : ℝ}
    (hT : (QPBXTCCertYH.YThrF3Cg Crec) P γ G C dstar βB c0 u v' K δ0) (cls : YClassR (F3g Crec P QUConst.qStar) γ)
    (hS : YSlotsR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (T3g Crec P QUConst.qStar) G
      (selY (F3g Crec P QUConst.qStar) γ (QPBXY.kTg Crec) cls) u v' K δ0)
    (hI : YInertSel (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) G
      (selY (F3g Crec P QUConst.qStar) γ (QPBXY.kTg Crec) cls)) :
    YTriStmtP (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (T3g Crec P QUConst.qStar)
      (QPBXY.kTg Crec) G C dstar :=
  yTriStmtP_of_partsS
    (QPBXTCCertYH.kcNum_T3Cg Crec hγ (cg := G.cg) u v' K δ0 hT.bt_pos
      (drConsts_T3g P hγ hT.bt_pos hT.bt_six hT.bt_eps hT.dstar_nonneg hT.delta) hT.small_c0
      hT.cg_ge hT.tag_one hT.u_nonneg hT.v_nonneg hT.K_nonneg hT.δ0_pos hT.up_u hT.up_v hT.up_K hT.up_δ)
    rfl _ (yCertR_selY_F3g P γ cls) hS hI

end QRNV
