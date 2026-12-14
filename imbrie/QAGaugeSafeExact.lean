import imbrie.QAGaugeSafeBX
import imbrie.QCurrentExactAssembly
import imbrie.QXFinal
import imbrie.QXFinal3

/-! # Exact localization with the isolated Type II domain -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RP QXFinal QXFinal3

namespace QAGauge.BoxSafe

structure RemainingGEC (P : DisorderLaw) where
  εx : ℝ
  εx_pos : 0 < εx
  par1 : I1FRun.Params
  rI : ℝ → ℝ
  rI_nonneg : ∀ γ, (FX P.densityBound εx).InRange γ → 0 ≤ rI γ
  rI_band : ∀ γ, (FX P.densityBound εx).InRange γ → rI γ ≤ Real.exp (-QPConstEx.lamT) / 12
  typeI_price : ∀ γ, (FX P.densityBound εx).InRange γ → ∀ L e n,
    law P (QPD4.typeIC (FX P.densityBound εx) par1 γ L e n) ≤ ENNReal.ofReal (rI γ ^ n)
  t2 : T2Side P (FX P.densityBound εx)
  typeII_cover : ∀ γ, (FX P.densityBound εx).InRange γ → ∀ L e,
    QPObs.capObs (FX P.densityBound εx) γ L e ⊆
      ⋃ n : ℕ, QPGhE.typeIIS (sem t2.T (FX P.densityBound εx) γ) t2.T (FX P.densityBound εx) γ L e (CD.scale e + n)
  ctx : ∀ γ, (FX P.densityBound εx).InRange γ → QPKeys.CtxBound (FX P.densityBound εx) γ
  box_len : ∀ γ, (FX P.densityBound εx).InRange γ → ∀ L ω, AJGood.UnitBox ω →
    (FX P.densityBound εx).HardIn L ω → ∀ j,
    ∀ i ∈ Weak.sel ((FX P.densityBound εx).Pr γ ω) ((FX P.densityBound εx).runAt γ ω L j).1.st,
      (boxG (FX P.densityBound εx).bp ((FX P.densityBound εx).Pr γ ω) 0
        ((FX P.densityBound εx).runAt γ ω L j).2 ((FX P.densityBound εx).runAt γ ω L j).1.st i).len ≤
        144978 * ((FX P.densityBound εx).P γ).a (j + 1)
  gapOwner : ∀ γ, (FX P.densityBound εx).InRange γ → QPRaise.GapOwner QPConstEx.MT (FX P.densityBound εx) γ
  compile : ∀ γ, (FX P.densityBound εx).InRange γ → QPLadder.Compile QPConstEx.MT (FX P.densityBound εx) γ

section Assembly
variable {P : DisorderLaw} (h : RemainingGEC P)

theorem kLegalGEC {γ : ℝ} : (QPT2Cat.kOf h.t2.T (FX P.densityBound h.εx) γ).Legal where
  GH_pos := h.t2.GH_pos
  V_nonneg := h.t2.V_nonneg
  Cκ_nonneg := h.t2.Cκ_nonneg
  κB_nonneg := h.t2.κB_nonneg
  g0_pos := h.t2.g0_pos
  ηJ_lt := h.t2.ηJ_lt
  τ0_pos := QPConstEx.τT_pos _
  τ0_le := (QPConstEx.τT_le _).trans (by norm_num)

theorem rII_nonnegGEC (γ : ℝ) (hγ : (FX P.densityBound h.εx).InRange γ) :
    0 ≤ QPT2Cat.rII P h.t2.T (FX P.densityBound h.εx) γ := by
  unfold QPT2Cat.rII
  have := Real.rpow_nonneg (eps_X hγ).1.le (QPT2Cat.kOf h.t2.T (FX P.densityBound h.εx) γ).η
  positivity

def seedPricesGEC (γ : ℝ) (hγ : (FX P.densityBound h.εx).InRange γ) :
    QPLadder.SeedPrices P (FX P.densityBound h.εx) γ QPConstEx.lamT where
  pre := QPPre.pre (FX P.densityBound h.εx) γ
  typeI := QPD4.typeIC (FX P.densityBound h.εx) h.par1 γ
  typeII := QPGhE.typeIIS (sem h.t2.T (FX P.densityBound h.εx) γ) h.t2.T (FX P.densityBound h.εx) γ
  rI := h.rI γ
  rII := QPT2Cat.rII P h.t2.T (FX P.densityBound h.εx) γ
  pre_local := QPPre.pre_local _ γ
  typeI_local := fun _ _ _ => QPCyl.cylHull_depOn _ _
  typeII_local := QPGhE.typeIIS_local _ h.t2.T _ γ
  pre_cover := by
    obtain ⟨-, c2, -⟩ := QPConstEx.pre_conds P.densityBound P le_rfl (inRange_P h.εx_pos hγ)
    exact QPPre.pre_cover _ γ (QPConstEx.τT_pos P.densityBound) c2
  typeI_cover :=
    QPD4.typeIC_cover (legal_X _ hγ) (consts_X _ h.εx_pos P le_rfl).tau_pos h.par1
      h.par1.ϑ_one (Cseed := 144978)
      ⟨QPConstEx.Cdim_ge _ _, fun L ω hu hh j i hi => h.box_len γ hγ L ω hu hh j i hi⟩
  typeII_cover := h.typeII_cover γ hγ
  pre_price := by
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ :=
      QPConstEx.pre_conds P.densityBound P le_rfl (inRange_P h.εx_pos hγ)
    exact QPPre.pre_price _ γ P QPConstEx.lamT c1 c2 c3 c4 c5 c6 c7
  rI_nonneg := h.rI_nonneg γ hγ
  rII_nonneg := rII_nonnegGEC h γ hγ
  rI_le := (h.rI_band γ hγ).trans exp_div_le
  rII_le := (h.t2.rII_band γ hγ).trans exp_div_le
  typeI_price := h.typeI_price γ hγ
  typeII_price :=
    QPGhE.typeIIS_price _ P h.t2.T h.t2.Ecat_nonneg _ γ (kLegalGEC h) (eps_X hγ).1 (eps_X hγ).2
  band := QPConstEx.band_of_le (h.rI_nonneg γ hγ) (rII_nonnegGEC h γ hγ) (h.rI_band γ hγ)
    (h.t2.rII_band γ hγ)

def inputsAtGEC (γ : ℝ) (hγ : (FX P.densityBound h.εx).InRange γ) :
    QPAssembly.InputsAt QPConstEx.MT (FX P.densityBound h.εx) P γ QPConstEx.lamT where
  seed := seedPricesGEC h γ hγ
  dich := QPFacts.dichotomy (legal_X _ hγ)
  run := QPFacts.runFacts (legal_X _ hγ)
  compile := h.compile γ hγ
  seedGeom := QPKeys.seedGeom (consts_X _ h.εx_pos P le_rfl) (seedConsts_c _ _) (h.ctx γ hγ)
  raise := QPRaise.raiseCover_of_gap (h.gapOwner γ hγ) (consts_X _ h.εx_pos P le_rfl)
    (keyConsts_c _ _) (QPFacts.runFacts (legal_X _ hγ)) (QPRaise.runExtra_of_legal (legal_X _ hγ))

end Assembly

open QCurrentExact

theorem exactQ_of_cover (P : DisorderLaw) (h : RemainingGEC P) : ExactQStatement P :=
  exactQ_of_family P (FX P.densityBound h.εx) QPConstEx.MT QPConstEx.lamT QPConstEx.hα
    (consts_X _ h.εx_pos P le_rfl) (QPElem.elem P)
    (fun γ hγ => ⟨inputsAtGEC h γ hγ⟩)
    (QXFinal.det P le_rfl h.εx_pos)

section Price
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par}

def remainingGC_of_priceg (hS : 0 < q.S)
    (hi : ∀ γ, (F3g Crec P q).InRange γ → Actual (T3g Crec P q) (F3g Crec P q) γ)
    (bx : ∀ γ, (F3g Crec P q).InRange γ → BXTheoremGF (T3g Crec P q) (F3g Crec P q) γ (cBXg Crec q))
    (t2_rl : ∀ γ, (F3g Crec P q).InRange γ → QPRLT2.RLT2Hyp (T3g Crec P q) (F3g Crec P q) γ)
    (price : ∀ γ, (F3g Crec P q).InRange γ → ∀ L e n,
      law P (QPD4.typeIC (F3g Crec P q) q.par1 γ L e n) ≤ ENNReal.ofReal (QPRLK.rI'' P (F3g Crec P q) QXFinal2.K1 γ ^ n)) :
    RemainingGEC P where
  εx := (εX3g Crec) P q
  εx_pos := εX3g_pos (C := Crec) P q hS
  par1 := q.par1
  rI := QPRLK.rI'' P (F3g Crec P q) QXFinal2.K1
  rI_nonneg := fun γ hγ => QPRLK.rI''_nonneg P _ QXFinal2.K1 γ (eps_X hγ).1
  rI_band := fun γ hγ => by
    have hε := (eps_X hγ).1
    refine QPRLK.rI''_band P _ QXFinal2.K1 γ QPConstEx.lamT (by rw [QXFinal2.etaI_eq]; exact QXFinal2.ηI_pos) hε ?_
    rw [QXFinal2.etaI_eq, EI''_eq]
    have h1 : QPConstEx.epsOf γ < min (QPConstEx.e26 P.densityBound) (εX3g Crec P q) :=
      QPConstEx.eps_lt_x (FX_pos (εX3g_pos (C := Crec) P q hS)) hγ
    have h2 : min (QPConstEx.e26 P.densityBound) (εX3g Crec P q) ≤ eI3 P :=
      (min_le_right _ _).trans (εX3g_le_I (C := Crec) P q)
    exact (h1.le.trans h2 : QPConstEx.epsOf γ ≤ eI3 P)
  typeI_price := fun γ hγ => price γ hγ
  t2 := QPConstEx.t2SideOfg P q.par1 (EencOf_nonneg q) (εX3g_pos (C := Crec) P q hS) (εX3g_le_II (C := Crec) P q)
  typeII_cover := fun γ hγ =>
    QPGhE.typeIIS_cover (legal_X _ hγ)
      (QPGhE.toCoverHypS (T3g Crec P q) (legal_X _ hγ) (actualBXGF (T3g Crec P q) (F3g Crec P q) γ (cBXg Crec q))
        (countHyp_actualGF (legal_X _ hγ) (QPCBoxEx.r1_c _ _) (QPCBoxEx.seed_c _ _) q.M
          (bx γ hγ))
        (ecat_ge3g (C := Crec) P q)

        (cert_actualGF (bx γ hγ))
        (budget_actualGF (bx γ hγ)
          (by show 2 * (QPConstEx.CT2 / 2) ≤ QPConstEx.CT2; linarith) le_rfl le_rfl le_rfl
          (eps_X hγ).1 (eps_X hγ).2 (QPConstEx.τT_pos _) (QPConstEx.τT_le_one _)
          (kappa_nonnegg (C := Crec) P q γ))
        (cover (hi γ hγ) (rowsOK_actualGF (bx γ hγ)) (QPGhE.coverOblS_semG (legal_X _ hγ) (QPConstEx.T2ofg_ϑ_one Crec _ _ _) (QPConstEx.τT_pos _)
          _ (t2_rl γ hγ) (rowsOK_actualGF (bx γ hγ)) (pivOK_actualGF (bx γ hγ)))))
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

end Price
end QAGauge.BoxSafe
