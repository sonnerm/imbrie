import imbrie.QRD4
import imbrie.QRD7Gen
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QXFinal2
import imbrie.QPT1Price
import imbrie.QPT1PriceRow
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QXFinal3
import imbrie.QPD4Wit
import imbrie.QPBXTCLinkF3
import imbrie.QPBXEncGRun
import imbrie.QPBXEncGNowB
import imbrie.QPBXTCCertPL
import imbrie.QPMergeBX
import imbrie.QPT2CatCode
import imbrie.QPSpineSel
import imbrie.QPPiv9bClose

/-! # QRD4S · scope of the `opIn`/`opInF` fields of the D4 spine

Trace (see `QR_D4S_log.md`): the spine reads `opIn` only through `QULr.t1ResBA_of_opIn`, and there only at
`LocRead` points of the FIRST disjunct, `x = sample ω`, `N = j + 1`, for a row witness `RowWit … ω H μ j`
(`0 < L`), at clocks `t < j + 1` (`locSupp_F3_of_opIn`: `t < jOf = j`; `outC_of_opIn`: `t ≤ k ≤ j`).
The second disjunct (`x ∈ Dr''`, `N = jOf`) is never read. `opInF` is already stated at witnesses only.

`DanFieldsCR` keeps exactly the first disjunct; `DanFieldsC` implies it; the spines are re-proved on it. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def QXFinal2

namespace QRD4S
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3 QPD4 QRD4

/-- The restricted plain clause: at the SAMPLE of a row witness, clocks `t < j + 1`. -/
def OpInW (P : DisorderLaw) : Prop :=
  ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j + 1,
      QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t

/-- `QULr.t1ResBA_of_opIn` with the completed clause read only at row-witness samples. -/
theorem t1ResBA_of_opInW {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
    (ho : ∀ L e r ω H μ j, RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L →
      ∀ t < j + 1, QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r
        ((F3 P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) t)
    (hF : ∀ L e r ω H μ j, RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L →
      ∀ t < j, QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t) :
    QULr.T1ResBA P QUConst.qStar γ 4000 0 := by
  have hL := QUDRFin.legal_F3 P QUConst.qStar hγ
  have hCA := QUSur.hCA_F3 P QUConst.qStar γ
  refine ⟨fun L e r ω H μ j hW hL0 => ?_, fun L e r ω H μ j hW hL0 k hk _ _ _ _ _ => ?_⟩
  · exact QUSup.locSupp_F3_of_opIn P QUConst.qStar hγ hW
      (fun t ht => ho L e r ω H μ j hW hL0 t (by have := QUSur.jOf_wit hL hW; omega))
      (hF L e r ω H μ j hW hL0)
  · exact ⟨QUSup.outF_of_opIn hL hCA hW (k := k) (by omega)
        (fun t ht => hF L e r ω H μ j hW hL0 t (by omega)) _,
      QUSup.outC_of_opIn hL hCA hW (k := k) (by omega)
        (fun t ht => ho L e r ω H μ j hW hL0 t (by omega)) _⟩

/-- `prin ∧ gate` from the restricted clauses. -/
theorem t1Cons_of_opInW {P : DisorderLaw}
    (opIn : OpInW P)
    (opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
      RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
        QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
          (QPT2Moment.sample (coords e) ω) t) :
    ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPRLK.PrinLocT1'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ ∧
        QPRLVGate.GateLocT1 (F3 P QUConst.qStar) QUConst.qStar.par1 γ :=
  QULr.t1Cons_of_resBA P QUConst.qStar (by norm_num) (by norm_num) (by norm_num)
    fun γ hγ => t1ResBA_of_opInW hγ (opIn γ hγ) (opInF γ hγ)

/-- **`DanFieldsC` with `opIn` restricted to row-witness samples.** -/
structure DanFieldsCR (P : DisorderLaw) : Prop where
  opIn : OpInW P
  opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  t2s : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QULt.ClsStepB (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  rows_late : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
    (rowBaseC'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    jOf (F3 P QUConst.qStar).par e ≠ 0 →
    Nonempty (RowCert (coords e) (rowEvC'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
      (tI (F3 P QUConst.qStar) γ n) (slopeI (F3 P QUConst.qStar) K1 γ n))

/-- `DanFieldsC` implies `DanFieldsCR` (take the first disjunct of `LocRead`). -/
theorem danFieldsCR_of_C {P : DisorderLaw} (h : DanFieldsC P) : DanFieldsCR P :=
  ⟨fun γ hγ L e r ω H μ j hW hL0 t ht =>
    h.opIn γ hγ L e r _ (j + 1) (Or.inl ⟨ω, H, μ, j, hW, hL0, rfl, rfl⟩) t ht,
   h.opInF, h.t2s, h.rows_late⟩

/-- `DanFieldsQCC` with `opIn` restricted. -/
structure DanFieldsQCCR (P : DisorderLaw) : Prop where
  opIn : OpInW P
  opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  t2s : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QULt.ClsStepB (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  chart : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L,
    QUMRun.StartHyp (F3 P QUConst.qStar) γ L ∧
      QUMRun.ClockHyp (F3 P QUConst.qStar) QUConst.qStar.par1 γ L
  radD : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
    (rowBaseC'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    jOf (F3 P QUConst.qStar).par e ≠ 0 →
    Nonempty (QCPair.FreeRowRad e
        (QCDom.DStar (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (Fr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) ∨
      Nonempty (QCPair.CoreRowRad (F3 P QUConst.qStar) γ e n
        (QCDom.DStar (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (Fr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r))

theorem danFieldsQCCR_of_QCC {P : DisorderLaw} (h : DanFieldsQCC P) : DanFieldsQCCR P :=
  ⟨(danFieldsCR_of_C (danFieldsC_of_QCC h)).opIn, h.opInF, h.t2s, h.chart, h.radD⟩

theorem danFieldsCR_of_QCCR {P : DisorderLaw} (h : DanFieldsQCCR P) : DanFieldsCR P :=
  ⟨h.opIn, h.opInF, h.t2s, fun γ hγ =>
    rowsLateC_qStar hγ (t1Cons_of_opInW h.opIn h.opInF γ hγ).1
      (t1Cons_of_opInW h.opIn h.opInF γ hγ).2 (h.chart γ hγ) (h.radD γ hγ)⟩

theorem remaining3CertGC_qStarR {P : DisorderLaw} (hD : DanFieldsCR P)
    (bx : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPGateC.BXTheoremG (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar)) :
    Remaining3CertGC P QUConst.qStar :=
  ⟨(QUConst.condQ_qStar P).S_pos, bx,
    QULt.t2_rl_F3L P QUConst.qStar (by norm_num) (by norm_num) (by norm_num) hD.t2s,
    fun γ hγ => rows_of_lateC QPMRStar.parBorel_qStar hγ
      (t1Cons_of_opInW hD.opIn hD.opInF γ hγ).1 (t1Cons_of_opInW hD.opIn hD.opInF γ hγ).2
      (hD.rows_late γ hγ)⟩

open QPBXTCLink QPBXEncGRun QPBXEncGNowB QPBXTCCertP QPMerge QPT2Cat QPSpine QPPiv9b

theorem qaStatement_spineIRCR (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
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
    (hD : DanFieldsCR P) : ImbrieModel.QAStatement P := by
  obtain ⟨hO, hB, hW⟩ := (QUConst.condQ_qStar P).flow_eq
  have hSG := fun γ (hγ : (F3 P QUConst.qStar).InRange γ) =>
    selCertG_spineIE P hγ (ι γ) (QPCodex.ledgOK_sp P hγ)
      (clsInputsE_of_R hγ (ι γ) (hCls γ hγ)) (hI γ hγ) (hGeo γ hγ)
  have hbx := QPMerge.bxG2_open (q := QUConst.qStar) (QUConst.condQ_qStar P).flow_nonneg
    (QUConst.condQ_qStar P).asm_row (Kc := Kc) (Kf := Kf) (Kw := Kw)
    (by rw [hO]; linarith) (by rw [hB]; linarith) (by rw [hW]; linarith) hCS hBR hLR hSG
  exact qaStatement_of_remaining3CertGC P (remaining3CertGC_qStarR hD hbx)

theorem qaStatement_spineRCR (P : DisorderLaw) {Kc Kf Kw : ℝ}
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
    (hD : DanFieldsCR P) : ImbrieModel.QAStatement P :=
  qaStatement_spineIRCR P (fun γ => inertSp (F3 P QUConst.qStar) γ) hKc hKf hKw hCS hBR hLR hCls hI hGeo hD

theorem qaStatement_spineQCRCR (P : DisorderLaw) {Kc Kf Kw : ℝ}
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
    (hD : DanFieldsQCCR P) : ImbrieModel.QAStatement P :=
  qaStatement_spineRCR P hKc hKf hKw hCS hBR hLR hCls hI hGeo (danFieldsCR_of_QCCR hD)

/-! ## Against `QRD7.CollarOpIn` -/

/-- **What `CollarOpIn` plus the zone route give for the restricted `opIn`**: at a row witness whose sample
lies in `Dr''` of some row `(n, r)` with `jOf ≠ 0` and nonempty `rowBase''`, at clocks `t < jOf = j`. -/
theorem opInW_pt_of_collar {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
    (hcol : QRD7.CollarOpIn P QUConst.qStar QUConst.qStar.par1 γ) {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} (hr : (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (h0 : jOf (F3 P QUConst.qStar).par e ≠ 0) {ω : Disorder}
    (hy : QPT2Moment.sample (coords e) ω ∈ Dr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    {t : ℕ} (ht : t < jOf (F3 P QUConst.qStar).par e) :
    QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 ((F3 P QUConst.qStar).D L)
      (QPT2Moment.sample (coords e) ω) t :=
  QRD7.opInLoc_F3 P QUConst.qStar hγ hcol hr h0 hy ht

end QRD4S

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QRD4S
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3 QPD4 QRD4

def OpInWg (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j + 1,
      QUSur.OpInLoc (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3g Crec P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t

end QRD4S
namespace QRD4S
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3 QPD4 QRD4

theorem t1ResBA_of_opInWg {P : DisorderLaw} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (ho : ∀ L e r ω H μ j, RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L →
      ∀ t < j + 1, QUSur.OpInLoc (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
        ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) t)
    (hF : ∀ L e r ω H μ j, RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L →
      ∀ t < j, QUSur.OpInForm (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3g Crec P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t) :
    (QULr.T1ResBAg Crec) P QUConst.qStar γ 4000 0 := by
  have hL := QUDRFin.legal_F3g P QUConst.qStar hγ
  have hCA := (QUSur.hCA_F3g (Crec := Crec)) P QUConst.qStar γ
  refine ⟨fun L e r ω H μ j hW hL0 => ?_, fun L e r ω H μ j hW hL0 k hk _ _ _ _ _ => ?_⟩
  · exact QUSup.locSupp_F3_of_opIng P QUConst.qStar hγ hW
      (fun t ht => ho L e r ω H μ j hW hL0 t (by have := QUSur.jOf_wit hL hW; omega))
      (hF L e r ω H μ j hW hL0)
  · exact ⟨QUSup.outF_of_opIn hL hCA hW (k := k) (by omega)
        (fun t ht => hF L e r ω H μ j hW hL0 t (by omega)) _,
      QUSup.outC_of_opIn hL hCA hW (k := k) (by omega)
        (fun t ht => ho L e r ω H μ j hW hL0 t (by omega)) _⟩

theorem t1Cons_of_opInWg {P : DisorderLaw}
    (opIn : (OpInWg Crec) P)
    (opInF : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
      RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
        QUSur.OpInForm (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3g Crec P QUConst.qStar).D L)
          (QPT2Moment.sample (coords e) ω) t) :
    ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QPRLK.PrinLocT1'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ ∧
        QPRLVGate.GateLocT1 (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ :=
  QULr.t1Cons_of_resBAg P QUConst.qStar (by norm_num) (by norm_num) (by norm_num)
    fun γ hγ => t1ResBA_of_opInWg hγ (opIn γ hγ) (opInF γ hγ)

end QRD4S
