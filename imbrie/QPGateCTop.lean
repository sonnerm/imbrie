import imbrie.QPGateCBX
import imbrie.QPBXFTop
import imbrie.QPRun
import imbrie.QPObs
import imbrie.QPLadder
import imbrie.QPT1Def
import imbrie.QPConstExFam
import imbrie.QPConstExPre
import imbrie.QXFinal
import imbrie.QXFinal2
import imbrie.QPT1Price
import imbrie.QPT1PriceRow
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QXFinal3

/-! # QPGateCTop · route (C): the top-level assemblies with the Type II event `typeIIG`

Round of 2026-12-08. Log: `QP_GATEC_log.md`. New file; no existing file edited.

`QXFinal.Remaining.typeII_cover` and `QXFinal.seedPrices` fix the event `QPT2Cat.typeII`; `SeedPrices` and
`QPAssembly.qa_of_family` are generic in the event. So:

* `RemainingG P` = `QXFinal.Remaining P` with `typeII_cover` for `typeIIG`; `seedPricesG`, `inputsAtG`,
  **`qaStatement_of_remainingG`** (`qa_of_family` unchanged; locality `typeIIG_local`, price `typeIIG_price`
  at the SAME rate `rII`, so the band `T2Side.rII_band` is unchanged).
* `Remaining3CertG P q` (`QPBXF.Remaining3CertF` with `bx : BXTheoremG`), `toRemainingCG`,
  **`qaStatement_of_remaining3CertG`**.
* **`RemainingNowQG P`** (`QPBXF.RemainingNowQF` with `bx : BXTheoremG`; Dan's four fields verbatim),
  **`qaStatement_of_remainingNowQG`**, `remainingNowQG_of_QF` (given `MeasGap` at `F3`, `T3`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPObs QPLadder QPT1Def
  QPConstEx QXFinal QXFinal2

namespace QPGateC
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3

/-! ## 1. `Remaining` with the event `typeIIG` -/

/-- **`QXFinal.Remaining` with the Type II event of route (C)** (every other field verbatim). -/
structure RemainingG (P : DisorderLaw) where
  εx : ℝ
  εx_pos : 0 < εx
  par1 : I1FRun.Params
  rI : ℝ → ℝ
  rI_nonneg : ∀ γ, (FX P.densityBound εx).InRange γ → 0 ≤ rI γ
  rI_band : ∀ γ, (FX P.densityBound εx).InRange γ → rI γ ≤ Real.exp (-lamT) / 12
  typeI_price : ∀ γ, (FX P.densityBound εx).InRange γ → ∀ L e n,
    law P (QPT1Def.typeI (FX P.densityBound εx) par1 γ L e n) ≤ ENNReal.ofReal (rI γ ^ n)
  t2 : T2Side P (FX P.densityBound εx)
  /-- **the cover of `typeIIG`** (the one changed field) -/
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
variable {P : DisorderLaw} (h : RemainingG P)

theorem kLegalG {γ : ℝ} : (QPT2Cat.kOf h.t2.T (FX P.densityBound h.εx) γ).Legal where
  GH_pos := h.t2.GH_pos
  V_nonneg := h.t2.V_nonneg
  Cκ_nonneg := h.t2.Cκ_nonneg
  κB_nonneg := h.t2.κB_nonneg
  g0_pos := h.t2.g0_pos
  ηJ_lt := h.t2.ηJ_lt
  τ0_pos := τT_pos _
  τ0_le := (τT_le _).trans (by norm_num)

theorem rII_nonnegG (γ : ℝ) (hγ : (FX P.densityBound h.εx).InRange γ) :
    0 ≤ QPT2Cat.rII P h.t2.T (FX P.densityBound h.εx) γ := by
  unfold QPT2Cat.rII
  have := Real.rpow_nonneg (eps_X hγ).1.le (QPT2Cat.kOf h.t2.T (FX P.densityBound h.εx) γ).η
  positivity

/-- **`SeedPrices` at one coupling with the event `typeIIG`** (`QXFinal.seedPrices`, same proof). -/
def seedPricesG (γ : ℝ) (hγ : (FX P.densityBound h.εx).InRange γ) :
    SeedPrices P (FX P.densityBound h.εx) γ lamT where
  pre := QPPre.pre (FX P.densityBound h.εx) γ
  typeI := QPT1Def.typeI (FX P.densityBound h.εx) h.par1 γ
  typeII := typeIIG h.t2.T (FX P.densityBound h.εx) γ
  rI := h.rI γ
  rII := QPT2Cat.rII P h.t2.T (FX P.densityBound h.εx) γ
  pre_local := QPPre.pre_local _ γ
  typeI_local := QPT1Def.typeI_local _ h.par1 γ
  typeII_local := typeIIG_local h.t2.T _ γ
  pre_cover := by
    obtain ⟨-, c2, -⟩ := pre_conds P.densityBound P le_rfl (inRange_P h.εx_pos hγ)
    exact QPPre.pre_cover _ γ (τT_pos P.densityBound) c2
  typeI_cover :=
    QPT1Cover.typeI_cover (legal_X _ hγ) (consts_X _ h.εx_pos P le_rfl).tau_pos h.par1
      h.par1.ϑ_one (Cseed := 144978)
      ⟨Cdim_ge _ _, fun L ω hu hh j i hi => h.box_len γ hγ L ω hu hh j i hi⟩
  typeII_cover := h.typeII_cover γ hγ
  pre_price := by
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ :=
      pre_conds P.densityBound P le_rfl (inRange_P h.εx_pos hγ)
    exact QPPre.pre_price _ γ P lamT c1 c2 c3 c4 c5 c6 c7
  rI_nonneg := h.rI_nonneg γ hγ
  rII_nonneg := rII_nonnegG h γ hγ
  rI_le := (h.rI_band γ hγ).trans exp_div_le
  rII_le := (h.t2.rII_band γ hγ).trans exp_div_le
  typeI_price := h.typeI_price γ hγ
  typeII_price :=
    typeIIG_price P h.t2.T h.t2.Ecat_nonneg _ γ (kLegalG h) (eps_X hγ).1 (eps_X hγ).2
  band := band_of_le (h.rI_nonneg γ hγ) (rII_nonnegG h γ hγ) (h.rI_band γ hγ)
    (h.t2.rII_band γ hγ)

def inputsAtG (γ : ℝ) (hγ : (FX P.densityBound h.εx).InRange γ) :
    QPAssembly.InputsAt MT (FX P.densityBound h.εx) P γ lamT where
  seed := seedPricesG h γ hγ
  dich := QPFacts.dichotomy (legal_X _ hγ)
  run := QPFacts.runFacts (legal_X _ hγ)
  compile := h.compile γ hγ
  seedGeom := QPKeys.seedGeom (consts_X _ h.εx_pos P le_rfl) (seedConsts_c _ _) (h.ctx γ hγ)
  raise := QPRaise.raiseCover_of_gap (h.gapOwner γ hγ) (consts_X _ h.εx_pos P le_rfl)
    (keyConsts_c _ _) (QPFacts.runFacts (legal_X _ hγ)) (QPRaise.runExtra_of_legal (legal_X _ hγ))

end Assembly

/-- **`QAStatement P` from `RemainingG P`** (`QXFinal.qaStatement_of_remaining` with `typeIIG`). -/
theorem qaStatement_of_remainingG (P : DisorderLaw) (h : RemainingG P) : ImbrieModel.QAStatement P :=
  QPAssembly.qa_of_family P (FX P.densityBound h.εx) MT lamT hα
    (consts_X _ h.εx_pos P le_rfl) (QPElem.elem P)
    (fun γ hγ => ⟨inputsAtG h γ hγ⟩)
    (det P le_rfl h.εx_pos)

/-! ## 2. `Remaining3Cert` with `bx : BXTheoremG` -/

/-- **`QPBXF.Remaining3CertF` with `bx` on `D_c^{gap}`** (other fields verbatim). -/
structure Remaining3CertG (P : DisorderLaw) (q : QXFinal3.Par) : Prop where
  S_pos : 0 < q.S
  bx : ∀ γ, (F3 P q).InRange γ → BXTheoremG (T3 P q) (F3 P q) γ (cBX q)
  t2_rl : ∀ γ, (F3 P q).InRange γ → QPRLT2.RLT2Hyp (T3 P q) (F3 P q) γ
  rows : ∀ γ, (F3 P q).InRange γ → ∀ L e n (r : RowKey''),
    (rowBase'' (F3 P q) q.par1 γ L e n r).Nonempty →
    Nonempty (RowCert (coords e) (rowEv'' (F3 P q) q.par1 γ L e n r) (tI (F3 P q) γ n)
      (slopeI (F3 P q) K1 γ n))

section Build
variable {P : DisorderLaw} {q : QXFinal3.Par} (h : Remaining3CertG P q)
include h

/-- The `Remaining3CertF` with the same `S_pos`, `t2_rl`, `rows` (only for the Type I / constant fields). -/
theorem posCG : 0 < εX3 P q := εX3_pos P q h.S_pos

theorem t1HypCG (γ : ℝ) (hγ : (F3 P q).InRange γ) : T1Hyp'' P (F3 P q) q.par1 γ K1 := by
  have hCd : (0 : ℝ) ≤ (F3 P q).Cdim := by
    have := Cdim_ge P.densityBound (min (e26 P.densityBound) (εX3 P q))
    show (0 : ℝ) ≤ (FTc P.densityBound (min (e26 P.densityBound) (εX3 P q))).Cdim
    linarith
  exact QCPair.t1Hyp''_of_certs (legal_X _ hγ) (QPCBoxEx.r1_c _ _) (QPCBoxEx.seed_c _ _) K1
    (by norm_num [K1]) (by norm_num [K1]) ((consts_X _ (posCG h) P le_rfl).sched_P γ) hCd
    (h.rows γ hγ)

theorem rIC_bandG (γ : ℝ) (hγ : (F3 P q).InRange γ) :
    rI'' P (F3 P q) K1 γ ≤ Real.exp (-lamT) / 12 := by
  have hε := (eps_X hγ).1
  refine rI''_band P _ K1 γ lamT (by rw [etaI_eq]; exact ηI_pos) hε ?_
  rw [etaI_eq, EI''_eq]
  have h1 : epsOf γ < min (e26 P.densityBound) (εX3 P q) := eps_lt_x (FX_pos (posCG h)) hγ
  have h2 : min (e26 P.densityBound) (εX3 P q) ≤ eI3 P := (min_le_right _ _).trans (εX3_le_I P q)
  exact (h1.le.trans h2 : epsOf γ ≤ eI3 P)

theorem restHypCG (γ : ℝ) (hγ : (F3 P q).InRange γ) :
    RestHypG (T3 P q) (actualBXG (T3 P q) (F3 P q) γ (cBX q)) :=
  restHyp_actualG (legal_X _ hγ) (T2of_ϑ_one _ _ _) (τT_pos _) (h.t2_rl γ hγ) (h.bx γ hγ)
    (by show 2 * (CT2 / 2) ≤ CT2; linarith) le_rfl le_rfl le_rfl
    (eps_X hγ).1 (eps_X hγ).2 (τT_pos _) (τT_le_one _)
    (kappa_nonneg P q γ)

/-- **`RemainingG P` from `Remaining3CertG P q`** (`QPBXF.toRemainingCF` with `typeIIG_cover`). -/
def toRemainingCG : RemainingG P where
  εx := εX3 P q
  εx_pos := posCG h
  par1 := q.par1
  rI := rI'' P (F3 P q) K1
  rI_nonneg := fun γ hγ => rI''_nonneg P _ K1 γ (eps_X hγ).1
  rI_band := rIC_bandG h
  typeI_price := fun γ hγ => typeI_price'' (t1HypCG h γ hγ)
  t2 := QPConstEx.t2SideOf P q.par1 (EencOf_nonneg q) (posCG h) (εX3_le_II P q)
  typeII_cover := fun γ hγ =>
    typeIIG_cover (legal_X _ hγ)
      (toCoverHypG (T3 P q) (legal_X _ hγ) (actualBXG (T3 P q) (F3 P q) γ (cBX q))
        (countHyp_actualG (legal_X _ hγ) (QPCBoxEx.r1_c _ _) (QPCBoxEx.seed_c _ _) q.M
          (h.bx γ hγ))
        (ecat_ge3 P q) (restHypCG h γ hγ))
  ctx := fun _ hγ => ctx_of_all (QPCBoxEx.ctxAll_fin P.densityBound hγ)
  box_len := fun _ hγ =>
    box_len_of_ctx (consts_X _ (posCG h) P le_rfl) rfl rfl (QPCBoxEx.ctxAll_fin P.densityBound hγ)
  gapOwner := fun _ hγ =>
    QPCI.gapOwner
      (QPCI.ciHyp_run (legal_X _ hγ)
        (QPConstExRate.rateHyp_X P.densityBound h.S_pos (posCG h) (εX3_le_rate P q) hγ)
        (QPCI.Reg.scene_FX_all P.densityBound h.S_pos.le (posCG h) (εX3_le_All P q) hγ
          (QPCI.Iso.isoHyp_FX P.densityBound hγ))
        (QPConstExCI.epsCI_X P.densityBound h.S_pos.le QPCI.Reg.CremX_nonneg (posCG h)
          (εX3_le_CI P q) hγ)
        (QPConstExCI.dimC_X P.densityBound (εX3 P q)))
      (consts_X _ (posCG h) P le_rfl) (keyConsts_c _ _) (QPFacts.runFacts (legal_X _ hγ))
      (QPRaise.runExtra_of_legal (legal_X _ hγ))
  compile := QPCompRun.remaining_compile P (posCG h)

end Build

theorem qaStatement_of_remaining3CertG (P : DisorderLaw) {q : QXFinal3.Par}
    (h : Remaining3CertG P q) : ImbrieModel.QAStatement P :=
  qaStatement_of_remainingG P (toRemainingCG h)

/-! ## 3. `RemainingNowQ` with `bx : BXTheoremG` (Dan's fields verbatim) -/

/-- **`QPBXF.RemainingNowQF` with `bx` on `D_c^{gap}`**: Dan's four fields `opIn`, `opInF`, `t2s`,
`rows_late` verbatim; only our field `bx` changes (`BXTheoremF` ↦ `BXTheoremG`). -/
structure RemainingNowQG (P : DisorderLaw) : Prop where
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
  /-- Type II on `D_c^{gap}` (`BXTheoremG`) -/
  bx : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    BXTheoremG (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar)

theorem toRemaining3CertG {P : DisorderLaw} (h : RemainingNowQG P) :
    Remaining3CertG P QUConst.qStar :=
  ⟨(QUConst.condQ_qStar P).S_pos, h.bx,
    QULt.t2_rl_F3L P QUConst.qStar (by norm_num) (by norm_num) (by norm_num) h.t2s,
    fun γ hγ => QCCert.rows_of_late P hγ (QUFinQ.t1Cons_of_opIn h.opIn h.opInF γ hγ).1
      (QUFinQ.t1Cons_of_opIn h.opIn h.opInF γ hγ).2 (h.rows_late γ hγ)⟩

/-- **`QAStatement P` from `RemainingNowQG P`** (route (C): the Type II event on `D_c^{gap}`). -/
theorem qaStatement_of_remainingNowQG (P : DisorderLaw) (h : RemainingNowQG P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3CertG P (toRemaining3CertG h)

/-- **Dan's four fields** of `RemainingNowQF` / `RemainingNowQG` (verbatim; everything but `bx`). -/
structure DanFieldsQ (P : DisorderLaw) : Prop where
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

/-- Dan's fields are exactly those of `RemainingNowQF` other than `bx`. -/
theorem danFieldsQ_of_QF {P : DisorderLaw} (h : QPBXF.RemainingNowQF P) : DanFieldsQ P :=
  ⟨h.opIn, h.opInF, h.t2s, h.rows_late⟩

/-- `RemainingNowQG` from Dan's fields and our `bx`. -/
theorem remainingNowQG_of_dan {P : DisorderLaw} (hD : DanFieldsQ P)
    (bx : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      BXTheoremG (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar)) :
    RemainingNowQG P :=
  ⟨hD.opIn, hD.opInF, hD.t2s, hD.rows_late, bx⟩

/-- **The new interface is no stronger than `RemainingNowQF`** given the measurability of `D_c^{gap}` at
`T3`, `F3` (restriction lemma `QPGateCEv.cert_restrict`). -/
theorem remainingNowQG_of_QF {P : DisorderLaw}
    (hM : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e c,
      QPGateL.MeasGap (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ L e c)
    (h : QPBXF.RemainingNowQF P) : RemainingNowQG P :=
  ⟨h.opIn, h.opInF, h.t2s, h.rows_late, fun γ hγ => bxTheoremG_of_F (hM γ hγ) (h.bx γ hγ)⟩

end QPGateC
