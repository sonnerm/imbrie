import imbrie.QRRASpine
import imbrie.QRYS
import imbrie.QREncAsm
import imbrie.QRD4S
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
import imbrie.QPRLKRow
import imbrie.QXFinal3
import imbrie.QPD4PriceT
import imbrie.QPD4Cov
import imbrie.QRD4
import imbrie.QPT2CatCode
import imbrie.QPSpineSel
import imbrie.QPPiv9bSpine
import imbrie.QPGateCBX
import imbrie.QPGateCCover

/-! # QRSM · the merged QA spine `qaStatement_top`

Log: `imbrie/QR_SM_log.md`.

How the five lines fit (read off the code):

* The `qaStatement_spine*` family ends in `QRD4.qaStatement_of_remainingGC` (`RemainingGC`: `RemainingG` with the
  Type I event `typeIC`).  Its inputs split into three independent stages:
  (1) `bx : BXTheoremG` (encoder + class package + inertness + geometry);
  (2) `t2_rl : RLT2Hyp` (from `ClsStepB`);
  (3) the Type I price of `typeIC`.
* Line 1 (encoder) and line 5 (`InertSelW`) act on stage (1); line 2 (D4, restricted Dan fields) on stage (3).
  The class packages `ClsInputsW` (line 1) and `ClsInputsR` (line 2) are both implied by nothing common except
  `ClsInputsE` (`clsInputsE_of_W`, `clsInputsE_of_R`), and `selCertG_spineIES` takes `ClsInputsE`.
* Line 3 (`RemainingNowAC`) is NOT on `RemainingGC`.  It is a source of the Type I price from the frame route
  (`dr_AC`), through `QXFinal3.Remaining3`.  `typeIC ⊆ typeI` (`QPD4.typeIC_sub`), so the `typeI` price from
  `T1Hyp''` also prices `typeIC`.  Hence stage (3) has two alternative sources: Dan's row certificates
  (`RowsSrc`) or the frame route (`DRSrc`).
* Line 4 (`RemainingGE`) changes the Type II cover only; its cover is for `typeIIS (semF .. zeroClsF)`, and
  `CoverHypS.cert` is the Y certificate at the filtered semantics, which no BX package supplies
  (see `QRSME.lean` and the log). -/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal Matrix.Norms.L2Operator
open MeasureTheory
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPLadder QPT1Def
  QPConstEx QXFinal QXFinal2

namespace QRSM
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3 QPD4 QRD4

open QPT2Cat QPSpine QPPiv9b

/-! ## 1. The generic builder: `RemainingGC` from a Type I price -/

section Build
open QPGateC
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- **`RemainingGC P` from `bx`, `t2_rl` and the Type I price of `typeIC`** (the body of `QRD4.toRemainingGC`
with the row certificates abstracted into the price). -/
def remainingGC_of_price (hS : 0 < q.S)
    (bx : ∀ γ, (F3 P q).InRange γ → QPGateC.BXTheoremG (T3 P q) (F3 P q) γ (cBX q))
    (t2_rl : ∀ γ, (F3 P q).InRange γ → QPRLT2.RLT2Hyp (T3 P q) (F3 P q) γ)
    (price : ∀ γ, (F3 P q).InRange γ → ∀ L e n,
      law P (typeIC (F3 P q) q.par1 γ L e n) ≤ ENNReal.ofReal (rI'' P (F3 P q) K1 γ ^ n)) :
    RemainingGC P where
  εx := εX3 P q
  εx_pos := εX3_pos P q hS
  par1 := q.par1
  rI := rI'' P (F3 P q) K1
  rI_nonneg := fun γ hγ => rI''_nonneg P _ K1 γ (eps_X hγ).1
  rI_band := fun γ hγ => by
    have hε := (eps_X hγ).1
    refine rI''_band P _ K1 γ lamT (by rw [etaI_eq]; exact ηI_pos) hε ?_
    rw [etaI_eq, EI''_eq]
    have h1 : epsOf γ < min (e26 P.densityBound) (εX3 P q) := eps_lt_x (FX_pos (εX3_pos P q hS)) hγ
    have h2 : min (e26 P.densityBound) (εX3 P q) ≤ eI3 P := (min_le_right _ _).trans (εX3_le_I P q)
    exact (h1.le.trans h2 : epsOf γ ≤ eI3 P)
  typeI_price := fun γ hγ => price γ hγ
  t2 := QPConstEx.t2SideOf P q.par1 (EencOf_nonneg q) (εX3_pos P q hS) (εX3_le_II P q)
  typeII_cover := fun γ hγ =>
    QPGateC.typeIIG_cover (legal_X _ hγ)
      (toCoverHypG (T3 P q) (legal_X _ hγ) (actualBXG (T3 P q) (F3 P q) γ (cBX q))
        (countHyp_actualG (legal_X _ hγ) (QPCBoxEx.r1_c _ _) (QPCBoxEx.seed_c _ _) q.M
          (bx γ hγ))
        (ecat_ge3 P q)
        (restHyp_actualG (legal_X _ hγ) (T2of_ϑ_one _ _ _) (τT_pos _) (t2_rl γ hγ) (bx γ hγ)
          (by show 2 * (CT2 / 2) ≤ CT2; linarith) le_rfl le_rfl le_rfl
          (eps_X hγ).1 (eps_X hγ).2 (τT_pos _) (τT_le_one _)
          (kappa_nonneg P q γ)))
  ctx := fun _ hγ => ctx_of_all (QPCBoxEx.ctxAll_fin P.densityBound hγ)
  box_len := fun _ hγ =>
    box_len_of_ctx (consts_X _ (εX3_pos P q hS) P le_rfl) rfl rfl (QPCBoxEx.ctxAll_fin P.densityBound hγ)
  gapOwner := fun _ hγ =>
    QPCI.gapOwner
      (QPCI.ciHyp_run (legal_X _ hγ)
        (QPConstExRate.rateHyp_X P.densityBound hS (εX3_pos P q hS) (εX3_le_rate P q) hγ)
        (QPCI.Reg.scene_FX_all P.densityBound hS.le (εX3_pos P q hS) (εX3_le_All P q) hγ
          (QPCI.Iso.isoHyp_FX P.densityBound hγ))
        (QPConstExCI.epsCI_X P.densityBound hS.le QPCI.Reg.CremX_nonneg (εX3_pos P q hS)
          (εX3_le_CI P q) hγ)
        (QPConstExCI.dimC_X P.densityBound (εX3 P q)))
      (consts_X _ (εX3_pos P q hS) P le_rfl) (keyConsts_c _ _) (QPFacts.runFacts (legal_X _ hγ))
      (QPRaise.runExtra_of_legal (legal_X _ hγ))
  compile := QPCompRun.remaining_compile P (εX3_pos P q hS)

theorem qaStatement_of_price (hS : 0 < q.S)
    (bx : ∀ γ, (F3 P q).InRange γ → QPGateC.BXTheoremG (T3 P q) (F3 P q) γ (cBX q))
    (t2_rl : ∀ γ, (F3 P q).InRange γ → QPRLT2.RLT2Hyp (T3 P q) (F3 P q) γ)
    (price : ∀ γ, (F3 P q).InRange γ → ∀ L e n,
      law P (typeIC (F3 P q) q.par1 γ L e n) ≤ ENNReal.ofReal (rI'' P (F3 P q) K1 γ ^ n)) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remainingGC P (remainingGC_of_price hS bx t2_rl price)

end Build

/-! ## 2. The Type I price from the frame route (`dr_AC`, S2 repair (a)) -/

section DR
variable {P : DisorderLaw}

/-- **The four fields of `QRRA.RemainingNowAC` that price Type I** (everything but `t2` and `bx`, which belong
to the route-(A) Type II side; the G-stack takes them from the encoder and `ClsStepB`). -/
structure DRSrc (P : DisorderLaw) : Prop where
  opIn : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r x N, QUFinP.LocRead P γ L e r x N → ∀ t < N,
    QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t
  opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  reach : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QUFinP.ReachR (F3 P QUConst.qStar) QUConst.qStar.par1 γ (QUFinP.KB P QUConst.qStar 4000 0)
      (QUFinP.KmB P QUConst.qStar 4000 0) (QUFinP.KgB P QUConst.qStar 4000 0)
  dr_AC : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ), ∃ (βf : ℝ) (Jf : QUO2a.WtFam)
    (θ : (L : ℕ) → CD.Key → ℕ → RowKey'' → QUO2aRun.Bix → (e : CD.Key) → coords e → ℝ) (Nf : QUO2a.SumFam),
    QRRA.FrozenRouteAC P γ hγ βf Jf θ Nf

theorem t1Cons_of_DR (h : DRSrc P) :
    ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPRLK.PrinLocT1'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ ∧
        QPRLVGate.GateLocT1 (F3 P QUConst.qStar) QUConst.qStar.par1 γ :=
  QUFinP.t1Cons_of_resB P QUConst.qStar (by norm_num) (by norm_num) (by norm_num)
    fun γ hγ => QUFinP.t1ResB_of_opIn hγ (h.opIn γ hγ) (h.opInF γ hγ) (h.reach γ hγ)

theorem dr_of_DR (h : DRSrc P) :
    ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPRLK.DRT1Hyp'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ QXFinal2.K1 := by
  intro γ hγ
  obtain ⟨βf, Jf, θ, Nf, hd⟩ := h.dr_AC γ hγ
  have hd' := QRRA.frozenRoute_of_AC hd
  exact QUFin.dr_now hγ (QUFinP.ext_of_opInR hγ (h.opIn γ hγ)) (QUFinP.late_of_frozenRoute hd').1
    (QUFinP.late_of_frozenRoute hd').2

/-- **`T1Hyp''` at `qStar` from the frame route** (the body of `QXFinal3.t1Hyp`, with `iso`, `meas` proved). -/
theorem t1Hyp_of_DR (h : DRSrc P) (γ : ℝ) (hγ : (F3 P QUConst.qStar).InRange γ) :
    QPRLK.T1Hyp'' P (F3 P QUConst.qStar) QUConst.qStar.par1 γ K1 := by
  have hpos : 0 < εX3 P QUConst.qStar := εX3_pos P _ (QUConst.condQ_qStar P).S_pos
  have hCd : (0 : ℝ) ≤ (F3 P QUConst.qStar).Cdim := by
    have := Cdim_ge P.densityBound (min (e26 P.densityBound) (εX3 P QUConst.qStar))
    show (0 : ℝ) ≤ (FTc P.densityBound (min (e26 P.densityBound) (εX3 P QUConst.qStar))).Cdim
    linarith
  exact QPRLK.t1Hyp''_of (legal_X _ hγ) (QPCBoxEx.r1_c _ _) (QPCBoxEx.seed_c _ _) K1
    (by norm_num [K1]) ((consts_X _ hpos P le_rfl).sched_P γ) hCd
    (t1Cons_of_DR h γ hγ).1 (t1Cons_of_DR h γ hγ).2 (QPMRStar.meas_qStar P γ hγ) (dr_of_DR h γ hγ)

/-- **The Type I price of `typeIC` from the frame route**: `typeIC ⊆ typeI` and the `typeI` price. -/
theorem price_of_DR (h : DRSrc P) :
    ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e n,
      law P (typeIC (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n) ≤
        ENNReal.ofReal (rI'' P (F3 P QUConst.qStar) K1 γ ^ n) := by
  intro γ hγ L e n
  have hpos : 0 < εX3 P QUConst.qStar := εX3_pos P _ (QUConst.condQ_qStar P).S_pos
  exact (measure_mono (typeIC_sub (legal_X _ hγ) (consts_X _ hpos P le_rfl).tau_pos
    QUConst.qStar.par1.ϑ_one L e n)).trans (typeI_price'' (t1Hyp_of_DR h γ hγ) L e n)

end DR

/-! ## 3. The Type I price from Dan's row certificates (D4, restricted `opIn`) -/

section Rows
variable {P : DisorderLaw}

/-- **`QRD4S.DanFieldsCR` without `t2s`** (`t2s` is the class-step field of the Type II side). -/
structure RowsSrc (P : DisorderLaw) : Prop where
  opIn : QRD4S.OpInW P
  opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  rows_late : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
    (rowBaseC'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    jOf (F3 P QUConst.qStar).par e ≠ 0 →
    Nonempty (RowCert (coords e) (rowEvC'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
      (tI (F3 P QUConst.qStar) γ n) (slopeI (F3 P QUConst.qStar) K1 γ n))

theorem rowsSrc_of_CR (h : QRD4S.DanFieldsCR P) : RowsSrc P := ⟨h.opIn, h.opInF, h.rows_late⟩

/-- **The Type I price of `typeIC` from the row certificates** (`QRD4S.remaining3CertGC_qStarR`'s `rows`, then
`QRD4.t1HypCGC` and `typeIC_price`). -/
theorem price_of_rows (h : RowsSrc P) :
    ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e n,
      law P (typeIC (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n) ≤
        ENNReal.ofReal (rI'' P (F3 P QUConst.qStar) K1 γ ^ n) := by
  intro γ hγ L e n
  have hpos : 0 < εX3 P QUConst.qStar := εX3_pos P _ (QUConst.condQ_qStar P).S_pos
  have hCd : (0 : ℝ) ≤ (F3 P QUConst.qStar).Cdim := by
    have := Cdim_ge P.densityBound (min (e26 P.densityBound) (εX3 P QUConst.qStar))
    show (0 : ℝ) ≤ (FTc P.densityBound (min (e26 P.densityBound) (εX3 P QUConst.qStar))).Cdim
    linarith
  have hT : T1HypC'' P (F3 P QUConst.qStar) QUConst.qStar.par1 γ K1 := t1HypC''_of_certs (legal_X _ hγ) (consts_X _ hpos P le_rfl).tau_pos
    QUConst.qStar.par1.ϑ_one (QPCBoxEx.r1_c _ _) (QPCBoxEx.seed_c _ _) K1
    (by norm_num [K1]) (by norm_num [K1]) ((consts_X _ hpos P le_rfl).sched_P γ) hCd
    (rows_of_lateC QPMRStar.parBorel_qStar hγ
      (QRD4S.t1Cons_of_opInW h.opIn h.opInF γ hγ).1 (QRD4S.t1Cons_of_opInW h.opIn h.opInF γ hγ).2
      (h.rows_late γ hγ))
  exact typeIC_price (legal_X _ hγ) (consts_X _ hpos P le_rfl).tau_pos QUConst.qStar.par1.ϑ_one hT L e n

end Rows

/-! ## 4. The top inputs -/

/-- **Stage (1): `bx : BXTheoremG`** from the revised encoder (M1 removed, M3 charged once, M5 restated), the
common class package `ClsInputsE`, `InertSelW`, and geometry.  Same variables as
`QREnc.qaStatement_spineR` with `ClsInputsW ↦ ClsInputsE`, `YInertR ↦ InertSelW`. -/
structure BxInputs (P : DisorderLaw)
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) : Prop where
  /-- M5, the hard residual (four cursor-relative components, read along the revised guide) -/
  hard : ∀ γ, (F3 P QUConst.qStar).InRange γ → QREnc.HardResidualBoundR P γ
  /-- L1, the window bound `LabelBoundR` (bracketed by `LabelBound` and `2 · labHull`) -/
  window : ∀ γ, (F3 P QUConst.qStar).InRange γ → QREnc.LabelBoundR P QUConst.qStar γ 35000
  /-- M7-M9: the repaired class package (implied by `ClsInputsW` and by `ClsInputsR`) -/
  cls : ∀ γ, (F3 P QUConst.qStar).InRange γ → ClsInputsE P γ (geoI (F3 P QUConst.qStar) γ (ι γ))
  /-- M10: inertness of the selected class only (implied by `YInertR`) -/
  inert : ∀ γ, (F3 P QUConst.qStar).InRange γ → QRYS.InertSelW P γ (geoI (F3 P QUConst.qStar) γ (ι γ))
  /-- geometry/ledger (`GeoOpenR`) -/
  geo : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ),
    GeoOpenR P (geoI (F3 P QUConst.qStar) γ (ι γ)) hγ (ledSp P γ)

/-- **`bx : BXTheoremG`** from `BxInputs` (`QREnc.bx_of_flowR` with `QRYS.selCertG_spineIES`). -/
theorem bx_of_inputs {P : DisorderLaw} {ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop}
    (h : BxInputs P ι) :
    ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPGateC.BXTheoremG (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar) :=
  fun γ hγ => QREnc.bx_of_flowR P hγ
    (QREnc.flowR P hγ (QREnc.allRowsR_of_hard P hγ (h.hard γ hγ)) (h.window γ hγ))
    (QRYS.selCertG_spineIES hγ (ι γ) (QPCodex.ledgOK_sp P hγ) (h.cls γ hγ) (h.inert γ hγ) (h.geo γ hγ))

/-- **Stage (3): the two alternative sources of the Type I price.**  Dan's canonical row certificates
(`rows_late`, restricted `opIn`) or the frame route (`dr_AC`, S2 repair (a)). -/
def TypeISrc (P : DisorderLaw) : Prop := RowsSrc P ∨ DRSrc P

/-- **The hypotheses of `qaStatement_top`.** -/
structure TopInputs (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) : Prop where
  /-- stage (1) -/
  bx : BxInputs P ι
  /-- stage (2): the class step of `QULt.t2_rl_F3L` (Dan's `t2s`) -/
  t2s : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QULt.ClsStepB (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  /-- stage (3) -/
  typeI : TypeISrc P

theorem price_of_src {P : DisorderLaw} (h : TypeISrc P) :
    ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e n,
      law P (typeIC (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n) ≤
        ENNReal.ofReal (rI'' P (F3 P QUConst.qStar) K1 γ ^ n) :=
  h.elim price_of_rows price_of_DR

/-- **The stage-abstract form**: any source of `bx : BXTheoremG` (the revised encoder, or the old
`QPMerge.bxG2_open`) composes with `ClsStepB` and a Type I source. -/
theorem qaStatement_of_bx (P : DisorderLaw)
    (bx : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPGateC.BXTheoremG (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar))
    (t2s : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QULt.ClsStepB (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000)
    (src : TypeISrc P) : ImbrieModel.QAStatement P :=
  qaStatement_of_price (QUConst.condQ_qStar P).S_pos bx
    (QULt.t2_rl_F3L P QUConst.qStar (by norm_num) (by norm_num) (by norm_num) t2s) (price_of_src src)

/-- **`qaStatement_top`.** -/
theorem qaStatement_top (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (h : TopInputs P ι) : ImbrieModel.QAStatement P :=
  qaStatement_of_bx P (bx_of_inputs h.bx) h.t2s h.typeI

/-- The rows-route top theorem. -/
theorem qaStatement_topR (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (hb : BxInputs P ι)
    (hD : QRD4S.DanFieldsCR P) : ImbrieModel.QAStatement P :=
  qaStatement_top P ι ⟨hb, hD.t2s, Or.inl (rowsSrc_of_CR hD)⟩

/-- The frame-route top theorem: the Type I price from `RemainingNowAC`'s `opIn`, `opInF`, `reach`, `dr_AC`. -/
theorem qaStatement_topD (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (hb : BxInputs P ι)
    (t2s : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QULt.ClsStepB (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000)
    (hD : DRSrc P) : ImbrieModel.QAStatement P :=
  qaStatement_top P ι ⟨hb, t2s, Or.inr hD⟩

end QRSM

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QRSM
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3 QPD4 QRD4
open QPT2Cat QPSpine QPPiv9b
open QPGateC
variable {P : DisorderLaw} {q : QXFinal3.Par}

def remainingGC_of_priceg (hS : 0 < q.S)
    (bx : ∀ γ, (F3g Crec P q).InRange γ → QPGateC.BXTheoremG (T3g Crec P q) (F3g Crec P q) γ (cBXg Crec q))
    (t2_rl : ∀ γ, (F3g Crec P q).InRange γ → QPRLT2.RLT2Hyp (T3g Crec P q) (F3g Crec P q) γ)
    (price : ∀ γ, (F3g Crec P q).InRange γ → ∀ L e n,
      law P (typeIC (F3g Crec P q) q.par1 γ L e n) ≤ ENNReal.ofReal (rI'' P (F3g Crec P q) K1 γ ^ n)) :
    RemainingGC P where
  εx := (εX3g Crec) P q
  εx_pos := εX3g_pos (C := Crec) P q hS
  par1 := q.par1
  rI := rI'' P (F3g Crec P q) K1
  rI_nonneg := fun γ hγ => rI''_nonneg P _ K1 γ (eps_X hγ).1
  rI_band := fun γ hγ => by
    have hε := (eps_X hγ).1
    refine rI''_band P _ K1 γ lamT (by rw [etaI_eq]; exact ηI_pos) hε ?_
    rw [etaI_eq, EI''_eq]
    have h1 : epsOf γ < min (e26 P.densityBound) (εX3g Crec P q) := eps_lt_x (FX_pos (εX3g_pos (C := Crec) P q hS)) hγ
    have h2 : min (e26 P.densityBound) (εX3g Crec P q) ≤ eI3 P := (min_le_right _ _).trans (εX3g_le_I (C := Crec) P q)
    exact (h1.le.trans h2 : epsOf γ ≤ eI3 P)
  typeI_price := fun γ hγ => price γ hγ
  t2 := QPConstEx.t2SideOfg P q.par1 (EencOf_nonneg q) (εX3g_pos (C := Crec) P q hS) (εX3g_le_II (C := Crec) P q)
  typeII_cover := fun γ hγ =>
    QPGateC.typeIIG_cover (legal_X _ hγ)
      (toCoverHypG (T3g Crec P q) (legal_X _ hγ) (actualBXG (T3g Crec P q) (F3g Crec P q) γ (cBXg Crec q))
        (countHyp_actualG (legal_X _ hγ) (QPCBoxEx.r1_c _ _) (QPCBoxEx.seed_c _ _) q.M
          (bx γ hγ))
        (ecat_ge3g (C := Crec) P q)
        (restHyp_actualG (legal_X _ hγ) (T2ofg_ϑ_one Crec _ _ _) (τT_pos _) (t2_rl γ hγ) (bx γ hγ)
          (by show 2 * (CT2 / 2) ≤ CT2; linarith) le_rfl le_rfl le_rfl
          (eps_X hγ).1 (eps_X hγ).2 (τT_pos _) (τT_le_one _)
          (kappa_nonnegg (C := Crec) P q γ)))
  ctx := fun _ hγ => ctx_of_all (QPCBoxEx.ctxAll_fin P.densityBound hγ)
  box_len := fun _ hγ =>
    box_len_of_ctx (consts_X _ (εX3g_pos (C := Crec) P q hS) P le_rfl) rfl rfl (QPCBoxEx.ctxAll_fin P.densityBound hγ)
  gapOwner := fun _ hγ =>
    QPCI.gapOwner
      (QPCI.ciHyp_run (legal_X _ hγ)
        (QPConstExRate.rateHyp_X P.densityBound hS (εX3g_pos (C := Crec) P q hS) (εX3g_le_rate (C := Crec) P q) hγ)
        (QPCI.Reg.scene_FX_all P.densityBound hS.le (εX3g_pos (C := Crec) P q hS) (εX3g_le_All (C := Crec) P q) hγ
          (QPCI.Iso.isoHyp_FX P.densityBound hγ))
        (QPConstExCI.epsCI_X P.densityBound hS.le QPCI.Reg.CremX_nonneg (εX3g_pos (C := Crec) P q hS)
          (εX3g_le_CI (C := Crec) P q) hγ)
        (QPConstExCI.dimC_X P.densityBound (εX3g Crec P q)))
      (consts_X _ (εX3g_pos (C := Crec) P q hS) P le_rfl) (keyConsts_c _ _) (QPFacts.runFacts (legal_X _ hγ))
      (QPRaise.runExtra_of_legal (legal_X _ hγ))
  compile := QPCompRun.remaining_compile P (εX3g_pos (C := Crec) P q hS)

end QRSM
namespace QRSM
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3 QPD4 QRD4
open QPT2Cat QPSpine QPPiv9b
open QPGateC
variable {P : DisorderLaw} {q : QXFinal3.Par}

theorem qaStatement_of_priceg (hS : 0 < q.S)
    (bx : ∀ γ, (F3g Crec P q).InRange γ → QPGateC.BXTheoremG (T3g Crec P q) (F3g Crec P q) γ (cBXg Crec q))
    (t2_rl : ∀ γ, (F3g Crec P q).InRange γ → QPRLT2.RLT2Hyp (T3g Crec P q) (F3g Crec P q) γ)
    (price : ∀ γ, (F3g Crec P q).InRange γ → ∀ L e n,
      law P (typeIC (F3g Crec P q) q.par1 γ L e n) ≤ ENNReal.ofReal (rI'' P (F3g Crec P q) K1 γ ^ n)) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remainingGC P (remainingGC_of_priceg Crec hS bx t2_rl price)

end QRSM
namespace QRSM
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3 QPD4 QRD4
open QPT2Cat QPSpine QPPiv9b
variable {P : DisorderLaw}

structure DRSrcg (P : DisorderLaw) : Prop where
  opIn : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e r x N, (QUFinP.LocReadg Crec) P γ L e r x N → ∀ t < N,
    QUSur.OpInLoc (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3g Crec P QUConst.qStar).D L) x t
  opInF : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3g Crec P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  reach : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
    QUFinP.ReachR (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (QUFinP.KBg Crec P QUConst.qStar 4000 0)
      (QUFinP.KmBg Crec P QUConst.qStar 4000 0) (QUFinP.KgBg Crec P QUConst.qStar 4000 0)
  dr_AC : ∀ γ (hγ : (F3g Crec P QUConst.qStar).InRange γ), ∃ (βf : ℝ) (Jf : QUO2a.WtFam)
    (θ : (L : ℕ) → CD.Key → ℕ → RowKey'' → QUO2aRun.Bix → (e : CD.Key) → coords e → ℝ) (Nf : QUO2a.SumFam),
    (QRRA.FrozenRouteACg Crec) P γ hγ βf Jf θ Nf

end QRSM
namespace QRSM
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3 QPD4 QRD4
open QPT2Cat QPSpine QPPiv9b
variable {P : DisorderLaw}

theorem t1Cons_of_DRg (h : (DRSrcg Crec) P) :
    ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QPRLK.PrinLocT1'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ ∧
        QPRLVGate.GateLocT1 (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ :=
  QUFinP.t1Cons_of_resBg P QUConst.qStar (by norm_num) (by norm_num) (by norm_num)
    fun γ hγ => QUFinP.t1ResB_of_opIng hγ (h.opIn γ hγ) (h.opInF γ hγ) (h.reach γ hγ)

theorem dr_of_DRg (h : (DRSrcg Crec) P) :
    ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QPRLK.DRT1Hyp'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ QXFinal2.K1 := by
  intro γ hγ
  obtain ⟨βf, Jf, θ, Nf, hd⟩ := h.dr_AC γ hγ
  have hd' := QRRA.frozenRoute_of_ACg hd
  exact QUFin.dr_nowg hγ (QUFinP.ext_of_opInRg hγ (h.opIn γ hγ)) (QUFinP.late_of_frozenRouteg hd').1
    (QUFinP.late_of_frozenRouteg hd').2

theorem t1Hyp_of_DRg (h : (DRSrcg Crec) P) (γ : ℝ) (hγ : (F3g Crec P QUConst.qStar).InRange γ) :
    QPRLK.T1Hyp'' P (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ K1 := by
  have hpos : 0 < (εX3g Crec) P QUConst.qStar := εX3g_pos (C := Crec) P _ (QUConst.condQ_qStarg (Crec := Crec) P).S_pos
  have hCd : (0 : ℝ) ≤ (F3g Crec P QUConst.qStar).Cdim := by
    have := Cdim_ge P.densityBound (min (e26 P.densityBound) (εX3g Crec P QUConst.qStar))
    show (0 : ℝ) ≤ (FTc P.densityBound (min (e26 P.densityBound) (εX3g Crec P QUConst.qStar))).Cdim
    linarith
  exact QPRLK.t1Hyp''_of (legal_X _ hγ) (QPCBoxEx.r1_c _ _) (QPCBoxEx.seed_c _ _) K1
    (by norm_num [K1]) ((consts_X _ hpos P le_rfl).sched_P γ) hCd
    (t1Cons_of_DRg h γ hγ).1 (t1Cons_of_DRg h γ hγ).2 (QPMRStar.meas_qStarg (Crec := Crec) P γ hγ) (dr_of_DRg h γ hγ)

theorem price_of_DRg (h : (DRSrcg Crec) P) :
    ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e n,
      law P (typeIC (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n) ≤
        ENNReal.ofReal (rI'' P (F3g Crec P QUConst.qStar) K1 γ ^ n) := by
  intro γ hγ L e n
  have hpos : 0 < (εX3g Crec) P QUConst.qStar := εX3g_pos (C := Crec) P _ (QUConst.condQ_qStarg (Crec := Crec) P).S_pos
  exact (measure_mono (typeIC_sub (legal_X _ hγ) (consts_X _ hpos P le_rfl).tau_pos
    QUConst.qStar.par1.ϑ_one L e n)).trans (typeI_price'' (t1Hyp_of_DRg h γ hγ) L e n)

end QRSM
namespace QRSM
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3 QPD4 QRD4
open QPT2Cat QPSpine QPPiv9b
variable {P : DisorderLaw}

structure RowsSrcg (P : DisorderLaw) : Prop where
  opIn : (QRD4S.OpInWg Crec) P
  opInF : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3g Crec P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  rows_late : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
    (rowBaseC'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    jOf (F3g Crec P QUConst.qStar).par e ≠ 0 →
    Nonempty (RowCert (coords e) (rowEvC'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
      (tI (F3g Crec P QUConst.qStar) γ n) (slopeI (F3g Crec P QUConst.qStar) K1 γ n))

end QRSM
namespace QRSM
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3 QPD4 QRD4
open QPT2Cat QPSpine QPPiv9b
variable {P : DisorderLaw}

theorem price_of_rowsg (h : (RowsSrcg Crec) P) :
    ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e n,
      law P (typeIC (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n) ≤
        ENNReal.ofReal (rI'' P (F3g Crec P QUConst.qStar) K1 γ ^ n) := by
  intro γ hγ L e n
  have hpos : 0 < (εX3g Crec) P QUConst.qStar := εX3g_pos (C := Crec) P _ (QUConst.condQ_qStarg (Crec := Crec) P).S_pos
  have hCd : (0 : ℝ) ≤ (F3g Crec P QUConst.qStar).Cdim := by
    have := Cdim_ge P.densityBound (min (e26 P.densityBound) (εX3g Crec P QUConst.qStar))
    show (0 : ℝ) ≤ (FTc P.densityBound (min (e26 P.densityBound) (εX3g Crec P QUConst.qStar))).Cdim
    linarith
  have hT : T1HypC'' P (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ K1 := t1HypC''_of_certs (legal_X _ hγ) (consts_X _ hpos P le_rfl).tau_pos
    QUConst.qStar.par1.ϑ_one (QPCBoxEx.r1_c _ _) (QPCBoxEx.seed_c _ _) K1
    (by norm_num [K1]) (by norm_num [K1]) ((consts_X _ hpos P le_rfl).sched_P γ) hCd
    (rows_of_lateCg QPMRStar.parBorel_qStar hγ
      (QRD4S.t1Cons_of_opInWg h.opIn h.opInF γ hγ).1 (QRD4S.t1Cons_of_opInWg h.opIn h.opInF γ hγ).2
      (h.rows_late γ hγ))
  exact typeIC_price (legal_X _ hγ) (consts_X _ hpos P le_rfl).tau_pos QUConst.qStar.par1.ϑ_one hT L e n

end QRSM
namespace QRSM
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3 QPD4 QRD4
open QPT2Cat QPSpine QPPiv9b

structure BxInputsg (P : DisorderLaw)
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) : Prop where
  /-- M5, the hard residual (four cursor-relative components, read along the revised guide) -/
  hard : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → (QREnc.HardResidualBoundRg Crec) P γ
  /-- L1, the window bound `(LabelBoundRg Crec)` (bracketed by `LabelBound` and `2 · labHull`) -/
  window : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → (QREnc.LabelBoundRg Crec) P QUConst.qStar γ 35000
  /-- M7-M9: the repaired class package (implied by `ClsInputsW` and by `ClsInputsR`) -/
  cls : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → (ClsInputsEg Crec) P γ (geoI (F3g Crec P QUConst.qStar) γ (ι γ))
  /-- M10: inertness of the selected class only (implied by `YInertR`) -/
  inert : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → (QRYS.InertSelWg Crec) P γ (geoI (F3g Crec P QUConst.qStar) γ (ι γ))
  /-- geometry/ledger (`(GeoOpenRg Crec)`) -/
  geo : ∀ γ (hγ : (F3g Crec P QUConst.qStar).InRange γ),
    (GeoOpenRg Crec) P (geoI (F3g Crec P QUConst.qStar) γ (ι γ)) hγ (ledSpg Crec P γ)

end QRSM
namespace QRSM
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3 QPD4 QRD4
open QPT2Cat QPSpine QPPiv9b

theorem bx_of_inputsg {P : DisorderLaw} {ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop}
    (h : (BxInputsg Crec) P ι) :
    ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QPGateC.BXTheoremG (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ (cBXg Crec QUConst.qStar) :=
  fun γ hγ => QREnc.bx_of_flowRg P hγ
    (QREnc.flowRg P hγ (QREnc.allRowsR_of_hardg P hγ (h.hard γ hγ)) (h.window γ hγ))
    (QRYS.selCertG_spineIESg hγ (ι γ) (QPCodex.ledgOK_spg P hγ) (h.cls γ hγ) (h.inert γ hγ) (h.geo γ hγ))

end QRSM
namespace QRSM
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3 QPD4 QRD4
open QPT2Cat QPSpine QPPiv9b

def TypeISrcg (P : DisorderLaw) : Prop := (RowsSrcg Crec) P ∨ (DRSrcg Crec) P

structure TopInputsg (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) : Prop where
  /-- stage (1) -/
  bx : (BxInputsg Crec) P ι
  /-- stage (2): the class step of `QULt.t2_rl_F3Lg` (Dan's `t2s`) -/
  t2s : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
    QULt.ClsStepB (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ 0 4000
  /-- stage (3) -/
  typeI : (TypeISrcg Crec) P

end QRSM
namespace QRSM
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3 QPD4 QRD4
open QPT2Cat QPSpine QPPiv9b

theorem price_of_srcg {P : DisorderLaw} (h : (TypeISrcg Crec) P) :
    ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e n,
      law P (typeIC (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n) ≤
        ENNReal.ofReal (rI'' P (F3g Crec P QUConst.qStar) K1 γ ^ n) :=
  h.elim price_of_rowsg price_of_DRg

theorem qaStatement_of_bxg (P : DisorderLaw)
    (bx : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QPGateC.BXTheoremG (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ (cBXg Crec QUConst.qStar))
    (t2s : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QULt.ClsStepB (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ 0 4000)
    (src : (TypeISrcg Crec) P) : ImbrieModel.QAStatement P :=
  qaStatement_of_priceg (QUConst.condQ_qStarg (Crec := Crec) P).S_pos bx
    (QULt.t2_rl_F3Lg P QUConst.qStar (by norm_num) (by norm_num) (by norm_num) t2s) (price_of_srcg src)

theorem qaStatement_topg (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (h : (TopInputsg Crec) P ι) : ImbrieModel.QAStatement P :=
  qaStatement_of_bxg P (bx_of_inputsg h.bx) h.t2s h.typeI

end QRSM
