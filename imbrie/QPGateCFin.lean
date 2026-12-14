import imbrie.QPGateCAsm
import imbrie.QPGateCMeas
import imbrie.QPGateCTop
import imbrie.QPRun
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertY
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCertYH
import imbrie.QPFRowRad
import imbrie.QPBXTCLinkF3
import imbrie.QPBXEncFRun
import imbrie.QPBXFTop

/-! # QPGateCFin · route (C): SEL-CERT on `D_c^{gap}` at `F3 P qStar` with `cg = 1`, `bx`, and `QAStatement`

Round of 2026-12-08. Log: `QP_GATEC_log.md`. New file; no existing file edited.

* `selCertG_F3J`: SEL-CERT on `D_c^{gap}` at `F3 P qStar` from Y-TRI (`YTriStmtP`, domain-free, unchanged)
  and the joint-form lines on `D_c^{gap}`; measurability fully discharged (`measGap_F3`,
  `QPMR2.keptRowsDR_meas`).
* `SelInputsC P γ` (the open SEL-CERT inputs of route (C)) and **`selCertG_routeC`**: Y-TRI through
  `QPBXTCCertYH.yTri_F3C_selY` (`YThrF3C` at any `c₀ ≤ G.cg`), CORE-LEAD on `D_c^{gap}` through
  `coreLeadRG_of` at `G.cg ≤ 1` (gap clause from `LamGapLink`, `QPGateL.coreGapRGap_of`), lines through
  `linesJointGP_of_rows` with the OLD joint bundle `FrozenRowsJ` on `D_c`.
* `selInputsC_of_old`: the YThrF3 form (`c₀ = 1`) of the threshold input.
* **`bx_routeC`** (`BXTheoremG` at `qStar`), **`qaStatement_routeC`** (`QAStatement P` from Dan's four fields
  of `RemainingNowQF` verbatim, the open BX-run inputs PORT/BITS/LAB-RUN, and `SelInputsC`), and
  `remainingNowQG_of_QF'` (`RemainingNowQF ⇒ RemainingNowQG`, no hypothesis). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QPGateC

open QPBXTCCertP QPBXTCCert QPBXTCCertY QPBXTCCertYC QPBXTCCertYH
  QPFRowRad QPBXTCLink QPBXEncF QPBXF

section F3
variable (P : DisorderLaw)

/-- **SEL-CERT on `D_c^{gap}` at `F3 P qStar`** from Y-TRI and the joint-form lines on `D_c^{gap}`
(`QPFRowRad.selCertF_F3J` re-routed; MEAS on `D_c^{gap}` proved). -/
theorem selCertG_F3J {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}
    (hY : YTriStmtP (QXFinal3.F3 P QUConst.qStar) γ
      (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) QPBXY.kT G C dstar)
    (hL : LinesJointGStmtP (QXFinal3.F3 P QUConst.qStar) γ
      (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) G C dstar) :
    SelCertGStmt (QXFinal3.F3 P QUConst.qStar) γ
      (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) QPBXY.kT := by
  have hTL := QPBXTCCresFin.treeLink_F3O (Pd := P) (q := QUConst.qStar) hγ
  refine selCertG_of_partsJ (QPConstEx.K2_legal P.densityBound).V_nonneg ?_ ?_ hY hL ?_
  · intro L ω j i t hf pv τ hτ keep
    exact recRows_lex hγ hf (hTL L ω j i t hf) hτ pv keep
  · intro L ω j i t hf
    exact coords_F3 P QUConst.qStar (QUConst.condQ_qStar P).S_pos hγ L ω j i t hf
  · intro L ω j i t _ pv τ _ _ keep
    exact ⟨measGap_F3 P γ L _ _, fun r => (QPMR2.keptRowsDR_meas P γ L _ _ _ _).2 r⟩

/-- **The open SEL-CERT inputs of route (C) at `F3 P qStar`, `γ`**: a geometry `G` with `G.cg ≤ 1`, the Y-TRI
thresholds `YThrF3C` at some `c₀` (so `c₀ ≤ G.cg ≤ 1`), a Y class, `YSlotsR`, `YInertR` (Y-TRI's ladder), and a
leading-part provider `Λp` with FREE-COEF, the homogeneity clause of CORE-LEAD on `D_c^{gap}`, `LamGapLink`
and the joint bundle `FrozenRowsJ` (on `D_c`, unchanged) for every record. -/
def SelInputsC (γ : ℝ) : Prop :=
  ∃ (G : DRGeoP) (C : I1BRun.Consts) (dstar βB c0 u v' K δ0 : ℝ)
    (cls : YClassR (QXFinal3.F3 P QUConst.qStar) γ) (Λp : LeadProv),
    G.cg ≤ 1 ∧
    YThrF3C P γ G C dstar βB c0 u v' K δ0 ∧
    YSlotsR (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      (QXFinal3.T3 P QUConst.qStar) G (selY (QXFinal3.F3 P QUConst.qStar) γ QPBXY.kT cls) u v' K δ0 ∧
    YInertR (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) G ∧
    AllRec (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      (FreeCoefR Λp) ∧
    AllRec (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      (HomRG (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ G C dstar Λp) ∧
    AllRec (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      (fun L e _ c => LamGapLink Λp (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ L e c) ∧
    AllRec (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      (FrozenRowsJ (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ G Λp C dstar)

/-- **Route (C) SEL-CERT**: `SelInputsC` gives SEL-CERT on `D_c^{gap}` (Y-TRI at `cg ≥ c₀`, CORE-LEAD's gap at
`cg ≤ 1` on `D_c^{gap}`). -/
theorem selCertG_routeC {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ) (h : SelInputsC P γ) :
    SelCertGStmt (QXFinal3.F3 P QUConst.qStar) γ
      (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) QPBXY.kT := by
  obtain ⟨G, C, dstar, βB, c0, u, v', K, δ0, cls, Λp, hcg, hT, hS, hI, hF, hH, hLG, hR⟩ := h
  refine selCertG_F3J P hγ (yTri_F3C_selY P hγ hT cls hS hI) ?_
  refine linesJointGP_of_rows rfl hF (fun L ω j i t hf pv τ hτ hne keep => ?_) hR
  exact coreLeadRG_of hcg rfl (κB_T3_eq_bp P QUConst.qStar γ) (QXFinal.eps_X hγ).1.le
    (hH L ω j i t hf pv τ hτ hne keep) (hLG L ω j i t hf pv τ hτ hne keep)

/-- **The threshold input in the old form**: `YThrF3` (whose `cg_ge` is `1 ≤ G.cg`) and `G.cg ≤ 1` give
`SelInputsC`'s threshold at `c₀ = 1` (so `G.cg = 1`). -/
theorem selInputsC_of_old {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    {G : DRGeoP} {C : I1BRun.Consts} {dstar βB u v' K δ0 : ℝ}
    (cls : YClassR (QXFinal3.F3 P QUConst.qStar) γ) (Λp : LeadProv) (hcg : G.cg ≤ 1)
    (hT : YThrF3 P γ G C dstar βB u v' K δ0)
    (hS : YSlotsR (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      (QXFinal3.T3 P QUConst.qStar) G (selY (QXFinal3.F3 P QUConst.qStar) γ QPBXY.kT cls) u v' K δ0)
    (hI : YInertR (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) G)
    (hF : AllRec (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      (FreeCoefR Λp))
    (hH : AllRec (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      (HomRG (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ G C dstar Λp))
    (hLG : AllRec (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      (fun L e _ c => LamGapLink Λp (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ L e c))
    (hR : AllRec (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      (FrozenRowsJ (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ G Λp C dstar)) :
    SelInputsC P γ :=
  ⟨G, C, dstar, βB, 1, u, v', K, δ0, cls, Λp, hcg, yThrF3C_of_yThrF3 P hγ hT, hS, hI, hF, hH, hLG, hR⟩

/-- **`BXTheoremG` at `qStar` (route (C))**: `bx_open_QG` with SEL-CERT from `SelInputsC`. Open: PORT-RUN,
BITS-RUN-F (at `YRuleF3CO`), LAB-RUN-F (at `YRuleF3COG`), `SelInputsC`, and `qStar`'s count constants. -/
theorem bx_routeC {Ko Kp Kf Kw : ℝ} (hKo151 : 151 ≤ Ko)
    (hc0 : 0 ≤ QUConst.qStar.cO ∧ 0 ≤ QUConst.qStar.cB ∧ 0 ≤ QUConst.qStar.cW)
    (hc : (20 * QUConst.qStar.cO + 2 * QUConst.qStar.cB + 3 * QUConst.qStar.cW + 1) * Real.log 2 ≤
      QPConstEx.CT2 / 2)
    (hKo : 3 * Ko + 8 * Kp ≤ QUConst.qStar.cO) (hKb : 2 * Kf + Ko ≤ QUConst.qStar.cB)
    (hKw : 2 * Kw ≤ QUConst.qStar.cW)
    (hPR : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      PortRunStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kp)
    (hBR : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      BitsRunFStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      LabRunStmtF (YRuleF3COG (P := P) (q := QUConst.qStar) γ) Kw)
    (hSel : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ → SelInputsC P γ) :
    ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      BXTheoremG (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ
        (QXFinal3.cBX QUConst.qStar) :=
  bx_open_QG hKo151 hc0 hc hKo hKb hKw hPR hBR hLR fun γ hγ => selCertG_routeC P hγ (hSel γ hγ)

end F3

/-- **`RemainingNowQF ⇒ RemainingNowQG`** with no hypothesis (`MeasGap` at `F3`, `T3` is proved). -/
theorem remainingNowQG_of_QF' {P : DisorderLaw} (h : QPBXF.RemainingNowQF P) : RemainingNowQG P :=
  remainingNowQG_of_QF (fun γ _ L e c => measGap_F3 P γ L e c) h

/-- **`QAStatement P` by route (C)**: Dan's four fields of `RemainingNowQF` (verbatim), our open BX-run
inputs (PORT-RUN, BITS-RUN-F, LAB-RUN-F at `YRuleF3COG`), the count-constant conditions at `qStar`, and the
open SEL-CERT inputs `SelInputsC` (with `G.cg ≤ 1` admissible). -/
theorem qaStatement_routeC (P : DisorderLaw) {Ko Kp Kf Kw : ℝ} (hKo151 : 151 ≤ Ko)
    (hc0 : 0 ≤ QUConst.qStar.cO ∧ 0 ≤ QUConst.qStar.cB ∧ 0 ≤ QUConst.qStar.cW)
    (hc : (20 * QUConst.qStar.cO + 2 * QUConst.qStar.cB + 3 * QUConst.qStar.cW + 1) * Real.log 2 ≤
      QPConstEx.CT2 / 2)
    (hKo : 3 * Ko + 8 * Kp ≤ QUConst.qStar.cO) (hKb : 2 * Kf + Ko ≤ QUConst.qStar.cB)
    (hKw : 2 * Kw ≤ QUConst.qStar.cW)
    (hPR : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      PortRunStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kp)
    (hBR : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      BitsRunFStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      LabRunStmtF (YRuleF3COG (P := P) (q := QUConst.qStar) γ) Kw)
    (hSel : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ → SelInputsC P γ)
    (hD : DanFieldsQ P) : ImbrieModel.QAStatement P :=
  qaStatement_of_remainingNowQG P
    (remainingNowQG_of_dan hD (bx_routeC P hKo151 hc0 hc hKo hKb hKw hPR hBR hLR hSel))

end QPGateC
