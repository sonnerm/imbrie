import imbrie.QPBXF
import imbrie.QUFinQDC
import imbrie.QPRun
import imbrie.QPLadder
import imbrie.QPT1Def
import imbrie.QPConstExT2
import imbrie.QPConstExCut
import imbrie.QXFinal
import imbrie.QXFinal2
import imbrie.QPT1Price
import imbrie.QPT1PriceRow
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QXFinal3

/-! # QPBXFTop · the top-level assemblies with `bx` at filter level (`BXTheoremF`)

Log: `QP_BXF_log.md`.

The chain from the field `bx` to `QAStatement` (scoped in the log, §1): `QUFinQ.RemainingNowQ.bx` →
`QCCert.Remaining3Cert.bx` → `QCCert.toRemainingC`, which reads `bx` in exactly two places:
`QPBX.restHyp_actual` (fields `rowsOK`, `pivOK`, `cert`, `budget`; only `cert`, through
`QPBX.cert_actual`, reads `Spec.kept_dr`, and keeps only the filter) and `QPBX.countHyp_actual` (the
three `flow_*` fields). `QPT2Code.CoverHyp T F γ` does not mention the expansion, so the actual
expansion can be any `ActualBX` with `CountHyp` and `RestHyp`: here `QPBXF.actualBXF`.

* `Remaining3CertF P q` (`QCCert.Remaining3Cert` with `bx : … BXTheoremF …`), `toRemainingCF` (a copy of
  `QCCert.toRemainingC` with `restHyp_actualF`, `countHyp_actualF`), **`qaStatement_of_remaining3CertF`**;
  `remaining3CertF_of_cert`.
* **`RemainingNowQF P`** (`QUFinQ.RemainingNowQ` with `bx : … BXTheoremF …`),
  **`qaStatement_of_remainingNowQF`**, **`remainingNowQF_of_Q`** (the new interface is no stronger).
* The `D*` forms: `RemainingNowQDF`, `RemainingNowQCF` (the same change), their `toQF`, `qaStatement_*`,
  `remainingNowQDF_of_QD`, `remainingNowQCF_of_QC`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPLadder QPT1Def
  QPConstEx QXFinal QXFinal2

namespace QPBXF
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3

/-! ## 1. `Remaining3Cert` at filter level -/

/-- **`QCCert.Remaining3Cert` with `bx` at filter level** (`BXTheoremF` in place of `BXTheorem`;
the other fields verbatim). -/
structure Remaining3CertF (P : DisorderLaw) (q : QXFinal3.Par) : Prop where
  S_pos : 0 < q.S
  /-- Type II: the FILTER-level BX theorem (`BXTheoremF`, weaker than `BXTheorem` in the one field
  `kept_dr` ↦ `kept_filt`) -/
  bx : ∀ γ, (F3 P q).InRange γ → BXTheoremF (T3 P q) (F3 P q) γ (cBX q)
  t2_rl : ∀ γ, (F3 P q).InRange γ → QPRLT2.RLT2Hyp (T3 P q) (F3 P q) γ
  rows : ∀ γ, (F3 P q).InRange γ → ∀ L e n (r : RowKey''),
    (rowBase'' (F3 P q) q.par1 γ L e n r).Nonempty →
    Nonempty (RowCert (coords e) (rowEv'' (F3 P q) q.par1 γ L e n r) (tI (F3 P q) γ n)
      (slopeI (F3 P q) K1 γ n))

/-- `V ≥ 0` at `T3 P q` (as in `QCCert.restHypC`). -/
theorem V3_nonneg (P : DisorderLaw) (q : QXFinal3.Par) : 0 ≤ (T3 P q).K.V :=
  (K2_legal P.densityBound).V_nonneg

/-- **The certificate form gives the filter form.** -/
theorem remaining3CertF_of_cert {P : DisorderLaw} {q : QXFinal3.Par}
    (h : QCCert.Remaining3Cert P q) : Remaining3CertF P q :=
  ⟨h.S_pos, fun γ hγ => bxTheoremF_of_bxTheorem (V3_nonneg P q) (h.bx γ hγ), h.t2_rl, h.rows⟩

section Build
variable {P : DisorderLaw} {q : QXFinal3.Par} (h : Remaining3CertF P q)
include h

theorem posCF : 0 < εX3 P q := εX3_pos P q h.S_pos

theorem t1HypCF (γ : ℝ) (hγ : (F3 P q).InRange γ) : T1Hyp'' P (F3 P q) q.par1 γ K1 := by
  have hCd : (0 : ℝ) ≤ (F3 P q).Cdim := by
    have := Cdim_ge P.densityBound (min (e26 P.densityBound) (εX3 P q))
    show (0 : ℝ) ≤ (FTc P.densityBound (min (e26 P.densityBound) (εX3 P q))).Cdim
    linarith
  exact QCPair.t1Hyp''_of_certs (legal_X _ hγ) (QPCBoxEx.r1_c _ _) (QPCBoxEx.seed_c _ _) K1
    (by norm_num [K1]) (by norm_num [K1]) ((consts_X _ (posCF h) P le_rfl).sched_P γ) hCd
    (h.rows γ hγ)

theorem rIC_bandF (γ : ℝ) (hγ : (F3 P q).InRange γ) :
    rI'' P (F3 P q) K1 γ ≤ Real.exp (-lamT) / 12 := by
  have hε := (eps_X hγ).1
  refine rI''_band P _ K1 γ lamT (by rw [etaI_eq]; exact ηI_pos) hε ?_
  rw [etaI_eq, EI''_eq]
  have h1 : epsOf γ < min (e26 P.densityBound) (εX3 P q) := eps_lt_x (FX_pos (posCF h)) hγ
  have h2 : min (e26 P.densityBound) (εX3 P q) ≤ eI3 P := (min_le_right _ _).trans (εX3_le_I P q)
  exact (h1.le.trans h2 : epsOf γ ≤ eI3 P)

def t2CF : T2Side P (F3 P q) :=
  QPConstEx.t2SideOf P q.par1 (EencOf_nonneg q) (posCF h) (εX3_le_II P q)

/-- **`RestHyp` for the filter-level actual expansion.** -/
theorem restHypCF (γ : ℝ) (hγ : (F3 P q).InRange γ) :
    QPT2Code.RestHyp (T3 P q) (actualBXF (T3 P q) (F3 P q) γ (cBX q)) :=
  restHyp_actualF (legal_X _ hγ) (T2of_ϑ_one _ _ _) (τT_pos _) (h.t2_rl γ hγ) (h.bx γ hγ)
    (by show 2 * (CT2 / 2) ≤ CT2; linarith) le_rfl le_rfl le_rfl
    (eps_X hγ).1 (eps_X hγ).2 (τT_pos _) (τT_le_one _)
    (kappa_nonneg P q γ)

/-- **`Remaining P` from `Remaining3CertF P q`** (`QCCert.toRemainingC` with the filter-level
actual expansion `actualBXF`). -/
def toRemainingCF : Remaining P where
  εx := εX3 P q
  εx_pos := posCF h
  par1 := q.par1
  rI := rI'' P (F3 P q) K1
  rI_nonneg := fun γ hγ => rI''_nonneg P _ K1 γ (eps_X hγ).1
  rI_band := rIC_bandF h
  typeI_price := fun γ hγ => typeI_price'' (t1HypCF h γ hγ)
  t2 := t2CF h
  typeII_cover := fun γ hγ =>
    QPT2Cover.typeII_cover (legal_X _ hγ)
      (QPT2Code.toCoverHyp (T3 P q) (legal_X _ hγ) (actualBXF (T3 P q) (F3 P q) γ (cBX q))
        (countHyp_actualF (legal_X _ hγ) (QPCBoxEx.r1_c _ _) (QPCBoxEx.seed_c _ _) q.M
          (h.bx γ hγ))
        (ecat_ge3 P q) (restHypCF h γ hγ))
  ctx := fun _ hγ => ctx_of_all (QPCBoxEx.ctxAll_fin P.densityBound hγ)
  box_len := fun _ hγ =>
    box_len_of_ctx (consts_X _ (posCF h) P le_rfl) rfl rfl (QPCBoxEx.ctxAll_fin P.densityBound hγ)
  gapOwner := fun _ hγ =>
    QPCI.gapOwner
      (QPCI.ciHyp_run (legal_X _ hγ)
        (QPConstExRate.rateHyp_X P.densityBound h.S_pos (posCF h) (εX3_le_rate P q) hγ)
        (QPCI.Reg.scene_FX_all P.densityBound h.S_pos.le (posCF h) (εX3_le_All P q) hγ
          (QPCI.Iso.isoHyp_FX P.densityBound hγ))
        (QPConstExCI.epsCI_X P.densityBound h.S_pos.le QPCI.Reg.CremX_nonneg (posCF h)
          (εX3_le_CI P q) hγ)
        (QPConstExCI.dimC_X P.densityBound (εX3 P q)))
      (consts_X _ (posCF h) P le_rfl) (keyConsts_c _ _) (QPFacts.runFacts (legal_X _ hγ))
      (QPRaise.runExtra_of_legal (legal_X _ hγ))
  compile := QPCompRun.remaining_compile P (posCF h)

end Build

/-- **`QAStatement P` from `Remaining3CertF P q`.** -/
theorem qaStatement_of_remaining3CertF (P : DisorderLaw) {q : QXFinal3.Par}
    (h : Remaining3CertF P q) : ImbrieModel.QAStatement P :=
  qaStatement_of_remaining P (toRemainingCF h)

/-! ## 2. `RemainingNowQ` at filter level -/

/-- **`QUFinQ.RemainingNowQ` with `bx` at filter level**: the fields `opIn`, `opInF`, `t2s`,
`rows_late` verbatim; `bx : … BXTheoremF …` (weaker than `BXTheorem` in exactly the field
`kept_dr` ↦ `kept_filt`). -/
structure RemainingNowQF (P : DisorderLaw) : Prop where
  opIn : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r x N, QUFinP.LocRead P γ L e r x N → ∀ t < N,
    QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t
  opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  t2s : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QULt.ClsStepB (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  rows_late : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
    (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    jOf (F3 P QUConst.qStar).par e ≠ 0 →
    Nonempty (RowCert (coords e) (rowEv'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
      (tI (F3 P QUConst.qStar) γ n) (slopeI (F3 P QUConst.qStar) K1 γ n))
  /-- Type II at FILTER level (`BXTheoremF`) -/
  bx : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    BXTheoremF (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar)

/-- `Remaining3CertF P qStar` from `RemainingNowQF P` (`QUFinQ.toRemaining3Cert`, same proof). -/
theorem toRemaining3CertF {P : DisorderLaw} (h : RemainingNowQF P) :
    Remaining3CertF P QUConst.qStar :=
  ⟨(QUConst.condQ_qStar P).S_pos, h.bx,
    QULt.t2_rl_F3L P QUConst.qStar (by norm_num) (by norm_num) (by norm_num) h.t2s,
    fun γ hγ => QCCert.rows_of_late P hγ (QUFinQ.t1Cons_of_opIn h.opIn h.opInF γ hγ).1
      (QUFinQ.t1Cons_of_opIn h.opIn h.opInF γ hγ).2 (h.rows_late γ hγ)⟩

/-- **`QAStatement P` from `RemainingNowQF P`** (the top-level conclusion is unchanged). -/
theorem qaStatement_of_remainingNowQF (P : DisorderLaw) (h : RemainingNowQF P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3CertF P (toRemaining3CertF h)

/-- **The new interface is no stronger**: `RemainingNowQ P → RemainingNowQF P`. -/
theorem remainingNowQF_of_Q {P : DisorderLaw} (h : QUFinQ.RemainingNowQ P) : RemainingNowQF P :=
  ⟨h.opIn, h.opInF, h.t2s, h.rows_late,
    fun γ hγ => bxTheoremF_of_bxTheorem (V3_nonneg P QUConst.qStar) (h.bx γ hγ)⟩

/-! ## 3. The `D*` forms at filter level -/

/-- **`QUFinQ.RemainingNowQD` with `bx` at filter level** (other fields verbatim). -/
structure RemainingNowQDF (P : DisorderLaw) : Prop where
  opIn : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r x N, QUFinP.LocRead P γ L e r x N → ∀ t < N,
    QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t
  opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  t2s : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QULt.ClsStepB (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  wit : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
    jOf (F3 P QUConst.qStar).par e ≠ 0 →
    QCDom.WitAgree (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r
  iso_meas : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e (r : RowKey''),
    jOf (F3 P QUConst.qStar).par e ≠ 0 →
    QUDom.IsoMeas (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r
  radD : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
    (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    jOf (F3 P QUConst.qStar).par e ≠ 0 →
    Nonempty (QCPair.FreeRowRad e
        (QCDom.DStar (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (Fr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) ∨
      Nonempty (QCPair.CoreRowRad (F3 P QUConst.qStar) γ e n
        (QCDom.DStar (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (Fr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r))
  /-- Type II at FILTER level (`BXTheoremF`) -/
  bx : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    BXTheoremF (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar)

theorem RemainingNowQDF.toQF {P : DisorderLaw} (h : RemainingNowQDF P) : RemainingNowQF P :=
  ⟨h.opIn, h.opInF, h.t2s,
    fun γ hγ => QUFinQ.rowsLate_dStar_qStar hγ (QUFinQ.t1Cons_of_opIn h.opIn h.opInF γ hγ).1
      (QUFinQ.t1Cons_of_opIn h.opIn h.opInF γ hγ).2 (h.wit γ hγ) (h.iso_meas γ hγ) (h.radD γ hγ),
    h.bx⟩

theorem qaStatement_of_remainingNowQDF (P : DisorderLaw) (h : RemainingNowQDF P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remainingNowQF P h.toQF

theorem remainingNowQDF_of_QD {P : DisorderLaw} (h : QUFinQ.RemainingNowQD P) : RemainingNowQDF P :=
  ⟨h.opIn, h.opInF, h.t2s, h.wit, h.iso_meas, h.radD,
    fun γ hγ => bxTheoremF_of_bxTheorem (V3_nonneg P QUConst.qStar) (h.bx γ hγ)⟩

/-- **`QUFinQ.RemainingNowQC` with `bx` at filter level** (other fields verbatim). -/
structure RemainingNowQCF (P : DisorderLaw) : Prop where
  opIn : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r x N, QUFinP.LocRead P γ L e r x N → ∀ t < N,
    QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t
  opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  t2s : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QULt.ClsStepB (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  canon : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e (r : RowKey''),
    jOf (F3 P QUConst.qStar).par e ≠ 0 → 0 < L → QUDom.CanonLow P γ L e r
  chart : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L,
    QUMRun.StartHyp (F3 P QUConst.qStar) γ L ∧
      QUMRun.ClockHyp (F3 P QUConst.qStar) QUConst.qStar.par1 γ L
  radD : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
    (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    jOf (F3 P QUConst.qStar).par e ≠ 0 →
    Nonempty (QCPair.FreeRowRad e
        (QCDom.DStar (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (Fr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) ∨
      Nonempty (QCPair.CoreRowRad (F3 P QUConst.qStar) γ e n
        (QCDom.DStar (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (Fr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r))
  /-- Type II at FILTER level (`BXTheoremF`) -/
  bx : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    BXTheoremF (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar)

theorem RemainingNowQCF.toQDF {P : DisorderLaw} (h : RemainingNowQCF P) : RemainingNowQDF P :=
  ⟨h.opIn, h.opInF, h.t2s,
    fun γ hγ L e n r h0 => by
      rcases Nat.eq_zero_or_pos L with rfl | hL
      · exact QUFinQ.witAgree_L0
      · exact QUDom.witAgree_qStar hγ (h.opIn γ hγ) (h.opInF γ hγ) hL (h.canon γ hγ L e r h0 hL),
    fun γ hγ L e r _ => QUDom.isoMeas_of_chartHyp (h.chart γ hγ L).1 (h.chart γ hγ L).2,
    h.radD, h.bx⟩

theorem qaStatement_of_remainingNowQCF (P : DisorderLaw) (h : RemainingNowQCF P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remainingNowQDF P h.toQDF

theorem remainingNowQCF_of_QC {P : DisorderLaw} (h : QUFinQ.RemainingNowQC P) : RemainingNowQCF P :=
  ⟨h.opIn, h.opInF, h.t2s, h.canon, h.chart, h.radD,
    fun γ hγ => bxTheoremF_of_bxTheorem (V3_nonneg P QUConst.qStar) (h.bx γ hγ)⟩

end QPBXF
