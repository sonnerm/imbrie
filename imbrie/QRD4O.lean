import imbrie.QRD4OCons
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QXFinal
import imbrie.QXFinal2
import imbrie.QPT1Price
import imbrie.QPT1PriceRow
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QXFinal3
import imbrie.QPD4Wit
import imbrie.QRD4
import imbrie.QRD4W
import imbrie.QPBXTCLinkF3
import imbrie.QPBXEncGRun
import imbrie.QPBXEncGNowB
import imbrie.QPBXTCCertPL
import imbrie.QPMergeBX
import imbrie.QPT2CatCode
import imbrie.QPSpineSel
import imbrie.QPPiv9bClose

/-! # QRD4O · the D4 spine without `QRD4W.OpInWOff`

`QRD4W.qaStatement_spineRCW` carries `OpInSrc` = `CollarOpIn`, `CollarOpInJ`, `SampleInDr`, `OpInWOff`.
`OpInWOff` (the operator clause at witnesses that are not witnesses of a `rowBase''` row) is dropped: the T1 chain
(`T1ResBA`, `t1RunsKLp_BA`, `t1LocWRc_KB`, `GateLocT1`, `tests_of`, `mem_window_of` and its consumers) is restated
at the witnesses of `rowBase''` rows (`QRD4OChain`, `QRD4OCons`), and the spine reads only those.
`OpInSrcO` = `CollarOpIn`, `CollarOpInJ`, `SampleInDr`; every other hypothesis is verbatim. See `QR_D4O_log.md`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def QXFinal QXFinal2

namespace QRD4O
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3 QPD4 QRD4 QRD4W

/-! ## 1. Certificates of canonical rows from `PrinG`, `TestsG` -/

/-- `QRD4.rows_of_lateC` from `PrinG`, `TestsG`. -/
theorem rows_of_lateCG {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hPar : QPMR.ParBorel q.par1) (hγ : (F3 P q).InRange γ)
    (prin : PrinG (F3 P q) q.par1 γ) (tests : TestsG (F3 P q) q.par1 γ)
    (rows_late : ∀ L e n (r : RowKey''), (rowBaseC'' (F3 P q) q.par1 γ L e n r).Nonempty →
      jOf (F3 P q).par e ≠ 0 →
      Nonempty (RowCert (coords e) (rowEvC'' (F3 P q) q.par1 γ L e n r) (tI (F3 P q) γ n)
        (slopeI (F3 P q) K1 γ n))) :
    ∀ L e n (r : RowKey''), (rowBaseC'' (F3 P q) q.par1 γ L e n r).Nonempty →
      Nonempty (RowCert (coords e) (rowEvC'' (F3 P q) q.par1 γ L e n r) (tI (F3 P q) γ n)
        (slopeI (F3 P q) K1 γ n)) := by
  intro L e n r hr
  by_cases h0 : jOf (F3 P q).par e = 0
  · obtain ⟨c⟩ := rowCert_firstG K1 rfl (eps_X hγ).1 (eps_X hγ).2 (QPDRAe.κB_F3_nonneg P _)
      (QPDRAe.qm_F3_pos P _) prin tests (QUJetLab.firstStmt_F3 hγ)
      (QPMRFinal.meas_field P q hPar γ hγ L e n r)
      (hr.mono (rowBaseC_sub _ _ _ _ _ _ _)) h0
    exact ⟨rowCert_mono (rowEvC_sub _ _ _ _ _ _ _) c⟩
  · exact rows_late L e n r hr h0

/-- `QRD4.rowsLateC_qStar` from `PrinG`, `TestsG`. -/
theorem rowsLateC_qStarG {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
    (prin : PrinG (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (tests : TestsG (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (chart : ∀ L, QUMRun.StartHyp (F3 P QUConst.qStar) γ L ∧
      QUMRun.ClockHyp (F3 P QUConst.qStar) QUConst.qStar.par1 γ L)
    (radD : ∀ L e n (r : RowKey''),
      (rowBaseC'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (F3 P QUConst.qStar).par e ≠ 0 →
      Nonempty (QCPair.FreeRowRad e
          (QCDom.DStar (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
          (Fr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) ∨
        Nonempty (QCPair.CoreRowRad (F3 P QUConst.qStar) γ e n
          (QCDom.DStar (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
          (Fr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r))) :
    ∀ L e n (r : RowKey''),
      (rowBaseC'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (F3 P QUConst.qStar).par e ≠ 0 →
      Nonempty (RowCert (coords e) (rowEvC'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (tI (F3 P QUConst.qStar) γ n) (slopeI (F3 P QUConst.qStar) K1 γ n)) :=
  rowsLate_dStarCG (legal_X P.densityBound hγ) QPCI.Iso.iso_const_T K1 rfl (eps_X hγ).1 (eps_X hγ).2
    (QPDRAe.κB_F3_nonneg P _) (QPDRAe.qm_F3_pos P _) prin tests
    (fun L e n r _ => by
      rcases Nat.eq_zero_or_pos L with rfl | hL
      · exact witAgreeC_of QUFinQ.witAgree_L0
      · exact witAgreeC_F3 hγ hL)
    (fun L e n r h0 => QUDom.meas_window_dStar (QPMRStar.meas_qStar P γ hγ L e n r)
      (QUDom.isoMeas_of_chartHyp (chart L).1 (chart L).2))
    radD

/-! ## 2. The hypotheses: `OpInSrcO` and the spine -/

/-- The three facts that stand in for `opIn` (`QRD4W.OpInSrc` without `OpInWOff`). -/
structure OpInSrcO (P : DisorderLaw) : Prop where
  collar : ∀ γ, (F3 P QUConst.qStar).InRange γ → QRD7.CollarOpIn P QUConst.qStar QUConst.qStar.par1 γ
  collarJ : ∀ γ, (F3 P QUConst.qStar).InRange γ → CollarOpInJ P QUConst.qStar QUConst.qStar.par1 γ
  sample : ∀ γ, (F3 P QUConst.qStar).InRange γ → SampleInDr P γ

theorem opInWG_of_srcO {P : DisorderLaw} (s : OpInSrcO P) : OpInWG P :=
  opInW_of_collar s.collar s.collarJ s.sample

/-- `QRD4OChain.t1ConsG_of_opInWG` from `OpInSrcO` and `opInF`. -/
theorem t1ConsG_of_srcO {P : DisorderLaw} (s : OpInSrcO P)
    (opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
      RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
        QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
          (QPT2Moment.sample (coords e) ω) t) :
    ∀ γ, (F3 P QUConst.qStar).InRange γ →
      PrinG (F3 P QUConst.qStar) QUConst.qStar.par1 γ ∧ GateG (F3 P QUConst.qStar) QUConst.qStar.par1 γ :=
  t1ConsG_of_opInWG (opInWG_of_srcO s) opInF

/-- **`QRD4S.remaining3CertGC_qStarR` without `OpInWOff`.** -/
theorem remaining3CertGC_qStarO {P : DisorderLaw} (hD : DanFieldsCRn P) (s : OpInSrcO P)
    (bx : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPGateC.BXTheoremG (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar)) :
    Remaining3CertGC P QUConst.qStar :=
  ⟨(QUConst.condQ_qStar P).S_pos, bx,
    QULt.t2_rl_F3L P QUConst.qStar (by norm_num) (by norm_num) (by norm_num) hD.t2s,
    fun γ hγ => rows_of_lateCG QPMRStar.parBorel_qStar hγ
      (t1ConsG_of_srcO s hD.opInF γ hγ).1 (testsG_of (t1ConsG_of_srcO s hD.opInF γ hγ).2)
      (hD.rows_late γ hγ)⟩

/-- **`DanFieldsQCCRn` gives `DanFieldsCRn`** (`rows_late` from `PrinG`, `TestsG`, `chart`, `radD`). -/
theorem rowsLate_of_QCCRn {P : DisorderLaw} (s : OpInSrcO P) (h : DanFieldsQCCRn P) :
    ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
      (rowBaseC'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (F3 P QUConst.qStar).par e ≠ 0 →
      Nonempty (RowCert (coords e) (rowEvC'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (tI (F3 P QUConst.qStar) γ n) (slopeI (F3 P QUConst.qStar) K1 γ n)) :=
  fun γ hγ =>
    rowsLateC_qStarG hγ (t1ConsG_of_srcO s h.opInF γ hγ).1
      (testsG_of (t1ConsG_of_srcO s h.opInF γ hγ).2) (h.chart γ hγ) (h.radD γ hγ)

theorem danFieldsCRn_of_QCCRn {P : DisorderLaw} (s : OpInSrcO P) (h : DanFieldsQCCRn P) :
    DanFieldsCRn P :=
  ⟨h.opInF, h.t2s, rowsLate_of_QCCRn s h⟩

open QPBXTCLink QPBXEncGRun QPBXEncGNowB QPBXTCCertP QPMerge QPT2Cat QPSpine QPPiv9b

theorem qaStatement_spineIRCO (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    {Kc Kf Kw : ℝ} (hKc : Kc ≤ 19245 / 8) (hKf : Kf ≤ 49849 / 2) (hKw : Kw ≤ 35000)
    (hCS : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ConjSum2Stmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kc)
    (hBR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      BitsRunGStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      LabRunAllF2 (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) Kw)
    (hCls : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ClsInputsR P γ (geoI (F3 P QUConst.qStar) γ (ι γ)))
    (hI : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
        (geoI (F3 P QUConst.qStar) γ (ι γ)))
    (hGeo : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ),
      GeoOpenR P (geoI (F3 P QUConst.qStar) γ (ι γ)) hγ (ledSp P γ))
    (hD : DanFieldsCRn P) (hS : OpInSrcO P) : ImbrieModel.QAStatement P := by
  obtain ⟨hO, hB, hW⟩ := (QUConst.condQ_qStar P).flow_eq
  have hSG := fun γ (hγ : (F3 P QUConst.qStar).InRange γ) =>
    selCertG_spineIE P hγ (ι γ) (QPCodex.ledgOK_sp P hγ)
      (clsInputsE_of_R hγ (ι γ) (hCls γ hγ)) (hI γ hγ) (hGeo γ hγ)
  have hbx := QPMerge.bxG2_open (q := QUConst.qStar) (QUConst.condQ_qStar P).flow_nonneg
    (QUConst.condQ_qStar P).asm_row (Kc := Kc) (Kf := Kf) (Kw := Kw)
    (by rw [hO]; linarith) (by rw [hB]; linarith) (by rw [hW]; linarith) hCS hBR hLR hSG
  exact qaStatement_of_remaining3CertGC P (remaining3CertGC_qStarO hD hS hbx)

theorem qaStatement_spineRCO (P : DisorderLaw) {Kc Kf Kw : ℝ}
    (hKc : Kc ≤ 19245 / 8) (hKf : Kf ≤ 49849 / 2) (hKw : Kw ≤ 35000)
    (hCS : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ConjSum2Stmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kc)
    (hBR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      BitsRunGStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      LabRunAllF2 (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) Kw)
    (hCls : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ClsInputsR P γ (geoSp (F3 P QUConst.qStar) γ))
    (hI : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
        (geoSp (F3 P QUConst.qStar) γ))
    (hGeo : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ),
      GeoOpenR P (geoSp (F3 P QUConst.qStar) γ) hγ (ledSp P γ))
    (hD : DanFieldsCRn P) (hS : OpInSrcO P) : ImbrieModel.QAStatement P :=
  qaStatement_spineIRCO P (fun γ => inertSp (F3 P QUConst.qStar) γ) hKc hKf hKw hCS hBR hLR hCls hI hGeo
    hD hS

theorem qaStatement_spineQCRCO (P : DisorderLaw) {Kc Kf Kw : ℝ}
    (hKc : Kc ≤ 19245 / 8) (hKf : Kf ≤ 49849 / 2) (hKw : Kw ≤ 35000)
    (hCS : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ConjSum2Stmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kc)
    (hBR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      BitsRunGStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      LabRunAllF2 (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) Kw)
    (hCls : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ClsInputsR P γ (geoSp (F3 P QUConst.qStar) γ))
    (hI : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
        (geoSp (F3 P QUConst.qStar) γ))
    (hGeo : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ),
      GeoOpenR P (geoSp (F3 P QUConst.qStar) γ) hγ (ledSp P γ))
    (hD : DanFieldsQCCRn P) (hS : OpInSrcO P) : ImbrieModel.QAStatement P :=
  qaStatement_spineRCO P hKc hKf hKw hCS hBR hLR hCls hI hGeo (danFieldsCRn_of_QCCRn hS hD) hS

end QRD4O
