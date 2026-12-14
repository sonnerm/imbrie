import imbrie.QRSM
import imbrie.QRS6ERLT2Run
import imbrie.QPCyl
import imbrie.QPObs
import imbrie.QPLadder
import imbrie.QPConstExGeom
import imbrie.QXFinal
import imbrie.QXFinal2
import imbrie.QXFinal3
import imbrie.QPRLKey
import imbrie.QPD4Cov
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPGateCBX

/-! # QRSME · the event-fork variant `qaStatement_topE`

`QRSM.qaStatement_top` proves the Type II cover for route C's event `typeIIG` from `BXTheoremG` and `RLT2Hyp`
(`ClsStepB`).  Line 4 (S6e) replaces the event by `typeIIS (semF .. zeroClsF)`.  The cover then needs
(`QPGhE.toCoverHypS`): the same `recs`/`exec`/`short`/`budget` (σ-independent, from `BXTheoremG`), the
domain/row obligation `CoverOblS (semF ..)` (from `QRS6E.rlT2HypF_F3` and `rowsOK`/`pivOK` of `BXTheoremG`),
and the Y certificate `filtS (semF ..)` of every record, which is NOT a field of `SpecG`
(`QPGateCBX.lean:88` only has `kept_filtG`, the certificate at `semG`).  That certificate is `CertF`.

So `qaStatement_topE` swaps `ClsStepB` for `QPS6eIv.ClsStepF` and adds `CertF`; it is not implied by
`qaStatement_top`'s inputs. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical NNReal Matrix.Norms.L2Operator
open Set
open ImbrieModel PX PX.RP QPCyl QPObs QPLadder QPConstEx QXFinal QXFinal2

namespace QRSM
open QPRLK QXFinal3 QPD4
open QPT2Cat QPT2Cover QPT2Code

/-! ## 1. `RemainingGEC`: `typeIC` and `typeIIS` together -/

/-- **`RemainingG` with both forks**: the Type I event `typeIC` (D4) and the Type II event
`typeIIS (semF .. zeroClsF)` (S6e).  Only `typeI_price` and `typeII_cover` differ from `QPGateC.RemainingG`. -/
structure RemainingGEC (P : DisorderLaw) where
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
      ⋃ n : ℕ, QPGhE.typeIIS (QPGhE.semF t2.T (FX P.densityBound εx) γ
        (QPGhE.zeroClsF t2.T (FX P.densityBound εx) γ)) t2.T (FX P.densityBound εx) γ L e (CD.scale e + n)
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
variable {P : DisorderLaw} (h : RemainingGEC P)

theorem kLegalGEC {γ : ℝ} : (QPT2Cat.kOf h.t2.T (FX P.densityBound h.εx) γ).Legal where
  GH_pos := h.t2.GH_pos
  V_nonneg := h.t2.V_nonneg
  Cκ_nonneg := h.t2.Cκ_nonneg
  κB_nonneg := h.t2.κB_nonneg
  g0_pos := h.t2.g0_pos
  ηJ_lt := h.t2.ηJ_lt
  τ0_pos := τT_pos _
  τ0_le := (τT_le _).trans (by norm_num)

theorem rII_nonnegGEC (γ : ℝ) (hγ : (FX P.densityBound h.εx).InRange γ) :
    0 ≤ QPT2Cat.rII P h.t2.T (FX P.densityBound h.εx) γ := by
  unfold QPT2Cat.rII
  have := Real.rpow_nonneg (eps_X hγ).1.le (QPT2Cat.kOf h.t2.T (FX P.densityBound h.εx) γ).η
  positivity

def seedPricesGEC (γ : ℝ) (hγ : (FX P.densityBound h.εx).InRange γ) :
    SeedPrices P (FX P.densityBound h.εx) γ lamT where
  pre := QPPre.pre (FX P.densityBound h.εx) γ
  typeI := typeIC (FX P.densityBound h.εx) h.par1 γ
  typeII := QPGhE.typeIIS (QPGhE.semF h.t2.T (FX P.densityBound h.εx) γ
    (QPGhE.zeroClsF h.t2.T (FX P.densityBound h.εx) γ)) h.t2.T (FX P.densityBound h.εx) γ
  rI := h.rI γ
  rII := QPT2Cat.rII P h.t2.T (FX P.densityBound h.εx) γ
  pre_local := QPPre.pre_local _ γ
  typeI_local := fun _ _ _ => cylHull_depOn _ _
  typeII_local := QPGhE.typeIIS_local _ h.t2.T _ γ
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
  rII_nonneg := rII_nonnegGEC h γ hγ
  rI_le := (h.rI_band γ hγ).trans exp_div_le
  rII_le := (h.t2.rII_band γ hγ).trans exp_div_le
  typeI_price := h.typeI_price γ hγ
  typeII_price :=
    QPGhE.typeIIS_price _ P h.t2.T h.t2.Ecat_nonneg _ γ (kLegalGEC h) (eps_X hγ).1 (eps_X hγ).2
  band := band_of_le (h.rI_nonneg γ hγ) (rII_nonnegGEC h γ hγ) (h.rI_band γ hγ)
    (h.t2.rII_band γ hγ)

def inputsAtGEC (γ : ℝ) (hγ : (FX P.densityBound h.εx).InRange γ) :
    QPAssembly.InputsAt MT (FX P.densityBound h.εx) P γ lamT where
  seed := seedPricesGEC h γ hγ
  dich := QPFacts.dichotomy (legal_X _ hγ)
  run := QPFacts.runFacts (legal_X _ hγ)
  compile := h.compile γ hγ
  seedGeom := QPKeys.seedGeom (consts_X _ h.εx_pos P le_rfl) (seedConsts_c _ _) (h.ctx γ hγ)
  raise := QPRaise.raiseCover_of_gap (h.gapOwner γ hγ) (consts_X _ h.εx_pos P le_rfl)
    (keyConsts_c _ _) (QPFacts.runFacts (legal_X _ hγ)) (QPRaise.runExtra_of_legal (legal_X _ hγ))

end Assembly

theorem qaStatement_of_remainingGEC (P : DisorderLaw) (h : RemainingGEC P) : ImbrieModel.QAStatement P :=
  QPAssembly.qa_of_family P (FX P.densityBound h.εx) MT lamT hα
    (consts_X _ h.εx_pos P le_rfl) (QPElem.elem P)
    (fun γ hγ => ⟨inputsAtGEC h γ hγ⟩)
    (QXFinal.det P le_rfl h.εx_pos)

/-! ## 2. The cover from `BXTheoremG`, `ClsStepF` and `CertF` -/

section Cover
open QPGateC
variable {P : DisorderLaw}

/-- **`CertF`: the Y certificate of every record of `actualBXG` at the filtered semantics.**  The twin of
`QPGateCBX.cert_actualG` (`kept_filtG`), which `SpecG` supplies only at `semG`. -/
def CertF (P : DisorderLaw) : Prop :=
  ∀ γ, (F3 P QUConst.qStar).InRange γ →
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3 P QUConst.qStar) γ ω L j).ord.idx)
      (t : ShellIx (St (F3 P QUConst.qStar) γ ω L j).aIdx),
      CapFail (F3 P QUConst.qStar) γ L ω j i t →
      ∀ p ∈ recs (actualBXG (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar)) L ω j i t,
        QPGhE.filtS (QPGhE.semF (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ
          (QPGhE.zeroClsF (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ))
          (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ L (key (F3 P QUConst.qStar) γ ω L j i)
          (grade (F3 P QUConst.qStar) γ ω L j i) (toClass p.2)

/-- **`RemainingGEC P` from `bx`, `ClsStepF`, `CertF` and the Type I price.** -/
def remainingGEC_of_price (hS : 0 < (QUConst.qStar).S)
    (bx : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPGateC.BXTheoremG (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar))
    (clsF : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPS6eIv.ClsStepF (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000)
    (cert : CertF P)
    (price : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e n,
      law P (typeIC (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n) ≤
        ENNReal.ofReal (rI'' P (F3 P QUConst.qStar) K1 γ ^ n)) :
    RemainingGEC P where
  εx := εX3 P QUConst.qStar
  εx_pos := εX3_pos P _ hS
  par1 := QUConst.qStar.par1
  rI := rI'' P (F3 P QUConst.qStar) K1
  rI_nonneg := fun γ hγ => rI''_nonneg P _ K1 γ (eps_X hγ).1
  rI_band := fun γ hγ => by
    have hε := (eps_X hγ).1
    refine rI''_band P _ K1 γ lamT (by rw [etaI_eq]; exact ηI_pos) hε ?_
    rw [etaI_eq, EI''_eq]
    have h1 : epsOf γ < min (e26 P.densityBound) (εX3 P QUConst.qStar) :=
      eps_lt_x (FX_pos (εX3_pos P _ hS)) hγ
    have h2 : min (e26 P.densityBound) (εX3 P QUConst.qStar) ≤ eI3 P :=
      (min_le_right _ _).trans (εX3_le_I P _)
    exact (h1.le.trans h2 : epsOf γ ≤ eI3 P)
  typeI_price := fun γ hγ => price γ hγ
  t2 := QPConstEx.t2SideOf P QUConst.qStar.par1 (EencOf_nonneg QUConst.qStar) (εX3_pos P _ hS)
    (εX3_le_II P _)
  typeII_cover := fun γ hγ =>
    QPGhE.typeIIS_cover (legal_X _ hγ)
      (QPGhE.toCoverHypS (T3 P QUConst.qStar) (legal_X _ hγ)
        (actualBXG (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar))
        (countHyp_actualG (legal_X _ hγ) (QPCBoxEx.r1_c _ _) (QPCBoxEx.seed_c _ _) QUConst.qStar.M
          (bx γ hγ))
        (ecat_ge3 P QUConst.qStar)
        (cert γ hγ)
        (budget_actualG (bx γ hγ) (by show 2 * (CT2 / 2) ≤ CT2; linarith) le_rfl le_rfl le_rfl
          (eps_X hγ).1 (eps_X hγ).2 (τT_pos _) (τT_le_one _) (kappa_nonneg P QUConst.qStar γ))
        (QRS6E.coverOblS_semF_of_rlF (legal_X _ hγ) (T2of_ϑ_one _ _ _) rfl (τT_pos _) _
          (QRS6E.rlT2HypF_F3 P QUConst.qStar hγ (cp := 4000) (r0 := 0) (by norm_num) le_rfl
            (by norm_num) (clsF γ hγ) (QULt.rqT2B_F3 P QUConst.qStar hγ (by omega) le_rfl (by norm_num)))
          (rowsOK_actualG (bx γ hγ)) (pivOK_actualG (bx γ hγ))))
  ctx := fun _ hγ => ctx_of_all (QPCBoxEx.ctxAll_fin P.densityBound hγ)
  box_len := fun _ hγ =>
    box_len_of_ctx (consts_X _ (εX3_pos P _ hS) P le_rfl) rfl rfl (QPCBoxEx.ctxAll_fin P.densityBound hγ)
  gapOwner := fun _ hγ =>
    QPCI.gapOwner
      (QPCI.ciHyp_run (legal_X _ hγ)
        (QPConstExRate.rateHyp_X P.densityBound hS (εX3_pos P _ hS) (εX3_le_rate P _) hγ)
        (QPCI.Reg.scene_FX_all P.densityBound hS.le (εX3_pos P _ hS) (εX3_le_All P _) hγ
          (QPCI.Iso.isoHyp_FX P.densityBound hγ))
        (QPConstExCI.epsCI_X P.densityBound hS.le QPCI.Reg.CremX_nonneg (εX3_pos P _ hS)
          (εX3_le_CI P _) hγ)
        (QPConstExCI.dimC_X P.densityBound (εX3 P QUConst.qStar)))
      (consts_X _ (εX3_pos P _ hS) P le_rfl) (keyConsts_c _ _) (QPFacts.runFacts (legal_X _ hγ))
      (QPRaise.runExtra_of_legal (legal_X _ hγ))
  compile := QPCompRun.remaining_compile P (εX3_pos P _ hS)

end Cover

/-! ## 3. `qaStatement_topE` -/

/-- **The hypotheses of `qaStatement_topE`**: those of `TopInputs` with `ClsStepB` replaced by
`ClsStepF` and the extra certificate `CertF`. -/
structure TopInputsE (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) : Prop where
  bx : BxInputs P ι
  /-- the filtered class step (S6e / D3) -/
  clsF : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QPS6eIv.ClsStepF (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  /-- the Y certificate at the filtered semantics -/
  certF : CertF P
  typeI : TypeISrc P

/-- **`qaStatement_topE`**: the top theorem with the S6e event fork for Type II. -/
theorem qaStatement_topE (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (h : TopInputsE P ι) : ImbrieModel.QAStatement P :=
  qaStatement_of_remainingGEC P
    (remainingGEC_of_price (QUConst.condQ_qStar P).S_pos (bx_of_inputs h.bx) h.clsF h.certF
      (price_of_src h.typeI))

end QRSM
