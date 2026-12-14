import imbrie.QPD4Close
import imbrie.QPD4PriceT
import imbrie.QPPiv9bClose
import imbrie.QPCyl
import imbrie.QPRun
import imbrie.QPObs
import imbrie.QPLadder
import imbrie.QPT1Def
import imbrie.QPConstExFam
import imbrie.QXFinal
import imbrie.QXFinal2
import imbrie.QPT1Price
import imbrie.QPT1PriceRow
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QXFinal3
import imbrie.QPGateCTop
import imbrie.QPBXTCLinkF3
import imbrie.QPBXEncGRun
import imbrie.QPBXEncGNowB
import imbrie.QPBXTCCertPL
import imbrie.QPMergeBX
import imbrie.QPT2CatCode
import imbrie.QPSpineSel

/-! # QRD4 · D4 closed: the QA reduction on the canonical Type I event `typeIC`

REPAIR wiring (nothing existing is changed). Round R, item D4.

* §1 `rowCert_mono`, `rowsLateC_qStar`: certificates of canonical rows (`rowBaseC''`, `rowEvC''`) from `prin`,
  `gate`, `chart`, `radD` (on `D*`), with `WitAgreeC` supplied by `QPD4.witAgreeC_F3` (no hypothesis; at
  `L = 0` by `QUFinQ.witAgree_L0`), and the first clock from `QCCert.rowCert_first` on `rowBase''` restricted.
* §2 `RemainingGC P` (= `QPGateC.RemainingG P` with the Type I price stated for `typeIC`), `seedPricesGC`,
  `qaStatement_of_remainingGC`; `Remaining3CertGC P q` (rows only on `rowBaseC''`),
  `qaStatement_of_remaining3CertGC`.
* §3 `DanFieldsC` (rows_late on the canonical catalogue), `DanFieldsQCC` (the QC form with `canon` REMOVED and
  `radD` on canonical rows).
* §4 the spine: `qaStatement_spineIRC`, `qaStatement_spineRC`, `qaStatement_spineQCRC`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPCyl QPRun QPObs QPLadder QPT1Def
  QPConstEx QXFinal QXFinal2

namespace QRD4
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3 QPD4

/-! ## 1. Certificates of canonical rows -/

/-- A certificate for an event gives one for every subevent. -/
def rowCert_mono {T : Finset (ℤ × Fin 3)} {E E' : Set Disorder} {t s : ℝ} (hE : E' ⊆ E)
    (c : RowCert T E t s) : RowCert T E' t s :=
  { c with sub := hE.trans c.sub }

/-- **Certificates of every canonical row at a general `q`**: the first clock from `QCCert.rowCert_first`
(on `rowBase''`, restricted), the later clocks from the hypothesis `rows_late` on canonical rows. -/
theorem rows_of_lateC {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hPar : QPMR.ParBorel q.par1) (hγ : (F3 P q).InRange γ)
    (prin : PrinLocT1'' (F3 P q) q.par1 γ) (gate : QPRLVGate.GateLocT1 (F3 P q) q.par1 γ)
    (rows_late : ∀ L e n (r : RowKey''), (rowBaseC'' (F3 P q) q.par1 γ L e n r).Nonempty →
      jOf (F3 P q).par e ≠ 0 →
      Nonempty (RowCert (coords e) (rowEvC'' (F3 P q) q.par1 γ L e n r) (tI (F3 P q) γ n)
        (slopeI (F3 P q) K1 γ n))) :
    ∀ L e n (r : RowKey''), (rowBaseC'' (F3 P q) q.par1 γ L e n r).Nonempty →
      Nonempty (RowCert (coords e) (rowEvC'' (F3 P q) q.par1 γ L e n r) (tI (F3 P q) γ n)
        (slopeI (F3 P q) K1 γ n)) := by
  intro L e n r hr
  by_cases h0 : jOf (F3 P q).par e = 0
  · obtain ⟨c⟩ := QCCert.rowCert_first K1 rfl (eps_X hγ).1 (eps_X hγ).2 (QPDRAe.κB_F3_nonneg P _)
      (QPDRAe.qm_F3_pos P _) prin (QPRLVGate.tests_of gate) (QUJetLab.firstStmt_F3 hγ)
      (QPMRFinal.meas_field P q hPar γ hγ L e n r)
      (hr.mono (rowBaseC_sub _ _ _ _ _ _ _)) h0
    exact ⟨rowCert_mono (rowEvC_sub _ _ _ _ _ _ _) c⟩
  · exact rows_late L e n r hr h0

/-- **Later-clock certificates of canonical rows at `qStar` from the `D*` data** (`QUFinQ.rowsLate_dStar_qStar`
with `WitAgreeC` in place of `WitAgree`): `chart` for measurability, `radD` on canonical rows. -/
theorem rowsLateC_qStar {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
    (prin : PrinLocT1'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (gate : QPRLVGate.GateLocT1 (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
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
  rowsLate_dStarC (legal_X P.densityBound hγ) QPCI.Iso.iso_const_T K1 rfl (eps_X hγ).1 (eps_X hγ).2
    (QPDRAe.κB_F3_nonneg P _) (QPDRAe.qm_F3_pos P _) prin (QPRLVGate.tests_of gate)
    (fun L e n r _ => by
      rcases Nat.eq_zero_or_pos L with rfl | hL
      · exact witAgreeC_of QUFinQ.witAgree_L0
      · exact witAgreeC_F3 hγ hL)
    (fun L e n r h0 => QUDom.meas_window_dStar (QPMRStar.meas_qStar P γ hγ L e n r)
      (QUDom.isoMeas_of_chartHyp (chart L).1 (chart L).2))
    radD

/-! ## 2. `RemainingG` and `Remaining3CertG` on `typeIC` -/

open QPGateC in
/-- **`QPGateC.RemainingG` with the canonical Type I event**: the only changed field is `typeI_price`,
stated for `typeIC` (the cover is `typeIC_cover`, locality `cylHull_depOn`). -/
structure RemainingGC (P : DisorderLaw) where
  εx : ℝ
  εx_pos : 0 < εx
  par1 : I1FRun.Params
  rI : ℝ → ℝ
  rI_nonneg : ∀ γ, (FX P.densityBound εx).InRange γ → 0 ≤ rI γ
  rI_band : ∀ γ, (FX P.densityBound εx).InRange γ → rI γ ≤ Real.exp (-lamT) / 12
  typeI_price : ∀ γ, (FX P.densityBound εx).InRange γ → ∀ L e n,
    law P (typeIC (FX P.densityBound εx) par1 γ L e n) ≤ ENNReal.ofReal (rI γ ^ n)
  t2 : T2Side P (FX P.densityBound εx)
  typeII_cover : ∀ γ, (FX P.densityBound εx).InRange γ → ∀ L e,
    capObs (FX P.densityBound εx) γ L e ⊆
      ⋃ n : ℕ, typeIIG t2.T (FX P.densityBound εx) γ L e (CD.scale e + n)
  ctx : ∀ γ, (FX P.densityBound εx).InRange γ → QPKeys.CtxBound (FX P.densityBound εx) γ
  box_len : ∀ γ, (FX P.densityBound εx).InRange γ → ∀ L ω, AJGood.UnitBox ω →
    (FX P.densityBound εx).HardIn L ω → ∀ j,
    ∀ i ∈ Weak.sel ((FX P.densityBound εx).Pr γ ω) ((FX P.densityBound εx).runAt γ ω L j).1.st,
      (boxG (FX P.densityBound εx).bp ((FX P.densityBound εx).Pr γ ω) 0
        ((FX P.densityBound εx).runAt γ ω L j).2 ((FX P.densityBound εx).runAt γ ω L j).1.st i).len ≤
        144978 * ((FX P.densityBound εx).P γ).a (j + 1)
  gapOwner : ∀ γ, (FX P.densityBound εx).InRange γ → QPRaise.GapOwner MT (FX P.densityBound εx) γ
  compile : ∀ γ, (FX P.densityBound εx).InRange γ → Compile MT (FX P.densityBound εx) γ

section Assembly
variable {P : DisorderLaw} (h : RemainingGC P)

theorem kLegalGC {γ : ℝ} : (QPT2Cat.kOf h.t2.T (FX P.densityBound h.εx) γ).Legal where
  GH_pos := h.t2.GH_pos
  V_nonneg := h.t2.V_nonneg
  Cκ_nonneg := h.t2.Cκ_nonneg
  κB_nonneg := h.t2.κB_nonneg
  g0_pos := h.t2.g0_pos
  ηJ_lt := h.t2.ηJ_lt
  τ0_pos := τT_pos _
  τ0_le := (τT_le _).trans (by norm_num)

theorem rII_nonnegGC (γ : ℝ) (hγ : (FX P.densityBound h.εx).InRange γ) :
    0 ≤ QPT2Cat.rII P h.t2.T (FX P.densityBound h.εx) γ := by
  unfold QPT2Cat.rII
  have := Real.rpow_nonneg (eps_X hγ).1.le (QPT2Cat.kOf h.t2.T (FX P.densityBound h.εx) γ).η
  positivity

/-- **`SeedPrices` at one coupling with the events `typeIC` and `typeIIG`.** -/
def seedPricesGC (γ : ℝ) (hγ : (FX P.densityBound h.εx).InRange γ) :
    SeedPrices P (FX P.densityBound h.εx) γ lamT where
  pre := QPPre.pre (FX P.densityBound h.εx) γ
  typeI := typeIC (FX P.densityBound h.εx) h.par1 γ
  typeII := QPGateC.typeIIG h.t2.T (FX P.densityBound h.εx) γ
  rI := h.rI γ
  rII := QPT2Cat.rII P h.t2.T (FX P.densityBound h.εx) γ
  pre_local := QPPre.pre_local _ γ
  typeI_local := fun _ _ _ => cylHull_depOn _ _
  typeII_local := QPGateC.typeIIG_local h.t2.T _ γ
  pre_cover := by
    obtain ⟨-, c2, -⟩ := pre_conds P.densityBound P le_rfl (inRange_P h.εx_pos hγ)
    exact QPPre.pre_cover _ γ (τT_pos P.densityBound) c2
  typeI_cover :=
    typeIC_cover (legal_X _ hγ) (consts_X _ h.εx_pos P le_rfl).tau_pos h.par1
      h.par1.ϑ_one (Cseed := 144978)
      ⟨Cdim_ge _ _, fun L ω hu hh j i hi => h.box_len γ hγ L ω hu hh j i hi⟩
  typeII_cover := h.typeII_cover γ hγ
  pre_price := by
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ :=
      pre_conds P.densityBound P le_rfl (inRange_P h.εx_pos hγ)
    exact QPPre.pre_price _ γ P lamT c1 c2 c3 c4 c5 c6 c7
  rI_nonneg := h.rI_nonneg γ hγ
  rII_nonneg := rII_nonnegGC h γ hγ
  rI_le := (h.rI_band γ hγ).trans exp_div_le
  rII_le := (h.t2.rII_band γ hγ).trans exp_div_le
  typeI_price := h.typeI_price γ hγ
  typeII_price :=
    QPGateC.typeIIG_price P h.t2.T h.t2.Ecat_nonneg _ γ (kLegalGC h) (eps_X hγ).1 (eps_X hγ).2
  band := band_of_le (h.rI_nonneg γ hγ) (rII_nonnegGC h γ hγ) (h.rI_band γ hγ)
    (h.t2.rII_band γ hγ)

def inputsAtGC (γ : ℝ) (hγ : (FX P.densityBound h.εx).InRange γ) :
    QPAssembly.InputsAt MT (FX P.densityBound h.εx) P γ lamT where
  seed := seedPricesGC h γ hγ
  dich := QPFacts.dichotomy (legal_X _ hγ)
  run := QPFacts.runFacts (legal_X _ hγ)
  compile := h.compile γ hγ
  seedGeom := QPKeys.seedGeom (consts_X _ h.εx_pos P le_rfl) (seedConsts_c _ _) (h.ctx γ hγ)
  raise := QPRaise.raiseCover_of_gap (h.gapOwner γ hγ) (consts_X _ h.εx_pos P le_rfl)
    (keyConsts_c _ _) (QPFacts.runFacts (legal_X _ hγ)) (QPRaise.runExtra_of_legal (legal_X _ hγ))

end Assembly

/-- **`QAStatement P` from `RemainingGC P`.** -/
theorem qaStatement_of_remainingGC (P : DisorderLaw) (h : RemainingGC P) :
    ImbrieModel.QAStatement P :=
  QPAssembly.qa_of_family P (FX P.densityBound h.εx) MT lamT hα
    (consts_X _ h.εx_pos P le_rfl) (QPElem.elem P)
    (fun γ hγ => ⟨inputsAtGC h γ hγ⟩)
    (QXFinal.det P le_rfl h.εx_pos)

/-- **`QPGateC.Remaining3CertG` with the row certificates asked on the canonical catalogue only.** -/
structure Remaining3CertGC (P : DisorderLaw) (q : QXFinal3.Par) : Prop where
  S_pos : 0 < q.S
  bx : ∀ γ, (F3 P q).InRange γ → QPGateC.BXTheoremG (T3 P q) (F3 P q) γ (cBX q)
  t2_rl : ∀ γ, (F3 P q).InRange γ → QPRLT2.RLT2Hyp (T3 P q) (F3 P q) γ
  rows : ∀ γ, (F3 P q).InRange γ → ∀ L e n (r : RowKey''),
    (rowBaseC'' (F3 P q) q.par1 γ L e n r).Nonempty →
    Nonempty (RowCert (coords e) (rowEvC'' (F3 P q) q.par1 γ L e n r) (tI (F3 P q) γ n)
      (slopeI (F3 P q) K1 γ n))

section Build
open QPGateC
variable {P : DisorderLaw} {q : QXFinal3.Par} (h : Remaining3CertGC P q)
include h

theorem posCGC : 0 < εX3 P q := εX3_pos P q h.S_pos

theorem t1HypCGC (γ : ℝ) (hγ : (F3 P q).InRange γ) : T1HypC'' P (F3 P q) q.par1 γ K1 := by
  have hCd : (0 : ℝ) ≤ (F3 P q).Cdim := by
    have := Cdim_ge P.densityBound (min (e26 P.densityBound) (εX3 P q))
    show (0 : ℝ) ≤ (FTc P.densityBound (min (e26 P.densityBound) (εX3 P q))).Cdim
    linarith
  exact t1HypC''_of_certs (legal_X _ hγ) (consts_X _ (posCGC h) P le_rfl).tau_pos
    q.par1.ϑ_one (QPCBoxEx.r1_c _ _) (QPCBoxEx.seed_c _ _) K1
    (by norm_num [K1]) (by norm_num [K1]) ((consts_X _ (posCGC h) P le_rfl).sched_P γ) hCd
    (h.rows γ hγ)

theorem rIC_bandGC (γ : ℝ) (hγ : (F3 P q).InRange γ) :
    rI'' P (F3 P q) K1 γ ≤ Real.exp (-lamT) / 12 := by
  have hε := (eps_X hγ).1
  refine rI''_band P _ K1 γ lamT (by rw [etaI_eq]; exact ηI_pos) hε ?_
  rw [etaI_eq, EI''_eq]
  have h1 : epsOf γ < min (e26 P.densityBound) (εX3 P q) := eps_lt_x (FX_pos (posCGC h)) hγ
  have h2 : min (e26 P.densityBound) (εX3 P q) ≤ eI3 P := (min_le_right _ _).trans (εX3_le_I P q)
  exact (h1.le.trans h2 : epsOf γ ≤ eI3 P)

theorem restHypCGC (γ : ℝ) (hγ : (F3 P q).InRange γ) :
    RestHypG (T3 P q) (actualBXG (T3 P q) (F3 P q) γ (cBX q)) :=
  restHyp_actualG (legal_X _ hγ) (T2of_ϑ_one _ _ _) (τT_pos _) (h.t2_rl γ hγ) (h.bx γ hγ)
    (by show 2 * (CT2 / 2) ≤ CT2; linarith) le_rfl le_rfl le_rfl
    (eps_X hγ).1 (eps_X hγ).2 (τT_pos _) (τT_le_one _)
    (kappa_nonneg P q γ)

/-- **`RemainingGC P` from `Remaining3CertGC P q`.** -/
def toRemainingGC : RemainingGC P where
  εx := εX3 P q
  εx_pos := posCGC h
  par1 := q.par1
  rI := rI'' P (F3 P q) K1
  rI_nonneg := fun γ hγ => rI''_nonneg P _ K1 γ (eps_X hγ).1
  rI_band := rIC_bandGC h
  typeI_price := fun γ hγ =>
    typeIC_price (legal_X _ hγ) (consts_X _ (posCGC h) P le_rfl).tau_pos q.par1.ϑ_one
      (t1HypCGC h γ hγ)
  t2 := QPConstEx.t2SideOf P q.par1 (EencOf_nonneg q) (posCGC h) (εX3_le_II P q)
  typeII_cover := fun γ hγ =>
    QPGateC.typeIIG_cover (legal_X _ hγ)
      (toCoverHypG (T3 P q) (legal_X _ hγ) (actualBXG (T3 P q) (F3 P q) γ (cBX q))
        (countHyp_actualG (legal_X _ hγ) (QPCBoxEx.r1_c _ _) (QPCBoxEx.seed_c _ _) q.M
          (h.bx γ hγ))
        (ecat_ge3 P q) (restHypCGC h γ hγ))
  ctx := fun _ hγ => ctx_of_all (QPCBoxEx.ctxAll_fin P.densityBound hγ)
  box_len := fun _ hγ =>
    box_len_of_ctx (consts_X _ (posCGC h) P le_rfl) rfl rfl (QPCBoxEx.ctxAll_fin P.densityBound hγ)
  gapOwner := fun _ hγ =>
    QPCI.gapOwner
      (QPCI.ciHyp_run (legal_X _ hγ)
        (QPConstExRate.rateHyp_X P.densityBound h.S_pos (posCGC h) (εX3_le_rate P q) hγ)
        (QPCI.Reg.scene_FX_all P.densityBound h.S_pos.le (posCGC h) (εX3_le_All P q) hγ
          (QPCI.Iso.isoHyp_FX P.densityBound hγ))
        (QPConstExCI.epsCI_X P.densityBound h.S_pos.le QPCI.Reg.CremX_nonneg (posCGC h)
          (εX3_le_CI P q) hγ)
        (QPConstExCI.dimC_X P.densityBound (εX3 P q)))
      (consts_X _ (posCGC h) P le_rfl) (keyConsts_c _ _) (QPFacts.runFacts (legal_X _ hγ))
      (QPRaise.runExtra_of_legal (legal_X _ hγ))
  compile := QPCompRun.remaining_compile P (posCGC h)

end Build

theorem qaStatement_of_remaining3CertGC (P : DisorderLaw) {q : QXFinal3.Par}
    (h : Remaining3CertGC P q) : ImbrieModel.QAStatement P :=
  qaStatement_of_remainingGC P (toRemainingGC h)

/-! ## 3. Dan's fields on the canonical catalogue -/

/-- **`QPGateC.DanFieldsQ` with `rows_late` asked on canonical rows only** (`rowBaseC''`, `rowEvC''`).
This is the Prop the spine consumes for Type I (the fallback `CanonPriceHyp`, here with the operator clauses and
the class step as in `DanFieldsQ`). It is IMPLIED by `DanFieldsQ` (`danFieldsC_of_Q`). -/
structure DanFieldsC (P : DisorderLaw) : Prop where
  opIn : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r x N, QUFinP.LocRead P γ L e r x N → ∀ t < N,
    QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t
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

/-- `DanFieldsQ` implies `DanFieldsC` (restrict the certificates). -/
theorem danFieldsC_of_Q {P : DisorderLaw} (h : QPGateC.DanFieldsQ P) : DanFieldsC P :=
  ⟨h.opIn, h.opInF, h.t2s, fun γ hγ L e n r hr h0 => by
    obtain ⟨c⟩ := h.rows_late γ hγ L e n r (hr.mono (rowBaseC_sub _ _ _ _ _ _ _)) h0
    exact ⟨rowCert_mono (rowEvC_sub _ _ _ _ _ _ _) c⟩⟩

/-- **The QC form of Dan's fields with `canon` REMOVED** (discharged by `QPExt.canonLowC_F3` through
`QPD4.witAgreeC_F3`) and `radD` asked on canonical rows only. -/
structure DanFieldsQCC (P : DisorderLaw) : Prop where
  opIn : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r x N, QUFinP.LocRead P γ L e r x N → ∀ t < N,
    QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t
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

/-- `DanFieldsQC` implies `DanFieldsQCC` (drop `canon`, restrict `radD` to canonical rows). -/
theorem danFieldsQCC_of_QC {P : DisorderLaw} (h : QPMerge.DanFieldsQC P) : DanFieldsQCC P :=
  ⟨h.opIn, h.opInF, h.t2s, h.chart, fun γ hγ L e n r hr h0 =>
    h.radD γ hγ L e n r (hr.mono (rowBaseC_sub _ _ _ _ _ _ _)) h0⟩

/-- **`DanFieldsQCC` gives `DanFieldsC`**: `rows_late` on canonical rows from `prin`, `gate` (operator clauses),
`chart`, `radD`, with `WitAgreeC` a THEOREM (`witAgreeC_F3`). -/
theorem danFieldsC_of_QCC {P : DisorderLaw} (h : DanFieldsQCC P) : DanFieldsC P :=
  ⟨h.opIn, h.opInF, h.t2s, fun γ hγ =>
    rowsLateC_qStar hγ (QUFinQ.t1Cons_of_opIn h.opIn h.opInF γ hγ).1
      (QUFinQ.t1Cons_of_opIn h.opIn h.opInF γ hγ).2 (h.chart γ hγ) (h.radD γ hγ)⟩

/-- **`Remaining3CertGC P qStar` from `DanFieldsC` and `bx`.** -/
theorem remaining3CertGC_qStar {P : DisorderLaw} (hD : DanFieldsC P)
    (bx : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPGateC.BXTheoremG (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar)) :
    Remaining3CertGC P QUConst.qStar :=
  ⟨(QUConst.condQ_qStar P).S_pos, bx,
    QULt.t2_rl_F3L P QUConst.qStar (by norm_num) (by norm_num) (by norm_num) hD.t2s,
    fun γ hγ => rows_of_lateC QPMRStar.parBorel_qStar hγ
      (QUFinQ.t1Cons_of_opIn hD.opIn hD.opInF γ hγ).1 (QUFinQ.t1Cons_of_opIn hD.opIn hD.opInF γ hγ).2
      (hD.rows_late γ hγ)⟩

/-! ## 4. The spine on `typeIC` -/

open QPBXTCLink QPBXEncGRun QPBXEncGNowB QPBXTCCertP QPMerge QPT2Cat QPSpine QPPiv9b

/-- **`QPPiv9b.qaStatement_spineIR` on the canonical Type I event.** Same hypotheses, with `hD : DanFieldsC P`
(`rows_late` on canonical rows) in place of `QPGateC.DanFieldsQ P`. -/
theorem qaStatement_spineIRC (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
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
    (hD : DanFieldsC P) : ImbrieModel.QAStatement P := by
  obtain ⟨hO, hB, hW⟩ := (QUConst.condQ_qStar P).flow_eq
  have hSG := fun γ (hγ : (F3 P QUConst.qStar).InRange γ) =>
    selCertG_spineIE P hγ (ι γ) (QPCodex.ledgOK_sp P hγ)
      (clsInputsE_of_R hγ (ι γ) (hCls γ hγ)) (hI γ hγ) (hGeo γ hγ)
  have hbx := QPMerge.bxG2_open (q := QUConst.qStar) (QUConst.condQ_qStar P).flow_nonneg
    (QUConst.condQ_qStar P).asm_row (Kc := Kc) (Kf := Kf) (Kw := Kw)
    (by rw [hO]; linarith) (by rw [hB]; linarith) (by rw [hW]; linarith) hCS hBR hLR hSG
  exact qaStatement_of_remaining3CertGC P (remaining3CertGC_qStar hD hbx)

/-- **`QPPiv9b.qaStatement_spineR` on the canonical Type I event** (frozen geometry `geoSp`). -/
theorem qaStatement_spineRC (P : DisorderLaw) {Kc Kf Kw : ℝ}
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
    (hD : DanFieldsC P) : ImbrieModel.QAStatement P :=
  qaStatement_spineIRC P (fun γ => inertSp (F3 P QUConst.qStar) γ) hKc hKf hKw hCS hBR hLR hCls hI hGeo hD

/-- **`QPPiv9b.qaStatement_spineQCR` on the canonical Type I event**: Dan's later clocks in the QC form with
`canon` REMOVED (`DanFieldsQCC`). -/
theorem qaStatement_spineQCRC (P : DisorderLaw) {Kc Kf Kw : ℝ}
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
    (hD : DanFieldsQCC P) : ImbrieModel.QAStatement P :=
  qaStatement_spineRC P hKc hKf hKw hCS hBR hLR hCls hI hGeo (danFieldsC_of_QCC hD)

end QRD4

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QRD4
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3 QPD4

theorem rows_of_lateCg {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hPar : QPMR.ParBorel q.par1) (hγ : (F3g Crec P q).InRange γ)
    (prin : PrinLocT1'' (F3g Crec P q) q.par1 γ) (gate : QPRLVGate.GateLocT1 (F3g Crec P q) q.par1 γ)
    (rows_late : ∀ L e n (r : RowKey''), (rowBaseC'' (F3g Crec P q) q.par1 γ L e n r).Nonempty →
      jOf (F3g Crec P q).par e ≠ 0 →
      Nonempty (RowCert (coords e) (rowEvC'' (F3g Crec P q) q.par1 γ L e n r) (tI (F3g Crec P q) γ n)
        (slopeI (F3g Crec P q) K1 γ n))) :
    ∀ L e n (r : RowKey''), (rowBaseC'' (F3g Crec P q) q.par1 γ L e n r).Nonempty →
      Nonempty (RowCert (coords e) (rowEvC'' (F3g Crec P q) q.par1 γ L e n r) (tI (F3g Crec P q) γ n)
        (slopeI (F3g Crec P q) K1 γ n)) := by
  intro L e n r hr
  by_cases h0 : jOf (F3g Crec P q).par e = 0
  · obtain ⟨c⟩ := QCCert.rowCert_first K1 rfl (eps_X hγ).1 (eps_X hγ).2 (QPDRAe.κB_F3_nonnegg (Crec := Crec) P _)
      (QPDRAe.qm_F3_posg (Crec := Crec) P _) prin (QPRLVGate.tests_of gate) (QUJetLab.firstStmt_F3g hγ)
      (QPMRFinal.meas_fieldg (Crec := Crec) P q hPar γ hγ L e n r)
      (hr.mono (rowBaseC_sub _ _ _ _ _ _ _)) h0
    exact ⟨rowCert_mono (rowEvC_sub _ _ _ _ _ _ _) c⟩
  · exact rows_late L e n r hr h0

end QRD4
