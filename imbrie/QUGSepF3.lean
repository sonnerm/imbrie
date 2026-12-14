import imbrie.QUGSepWit
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QUGSepF3 · the witness's completed-state fields of `StepSt2` discharged at `F3` (worker QUGSep)

Round QA against upstream; log `QU_GSEP_log.md`.

At a row witness of a family with `FC.LegalRunHyp (F.P γ)` (true on the range of `F3`, `QXFinal.legal_X`),
the completed half of `QUGSep.StepRest` on the witness's run (`osup`, `psup`, and `asg`, `aop`, `pop` of
`GuardSep` on the completed state after the pass) is proved from the witness's `RowWit` and the clock's
`CClock.interC` (`stepRestC_runT`). What remains of the witness's step at clock `k` is the formal state's
`AsgSt` (`CClockF.st'`).

* `CClockF`, `CRunCF`: `QPLR.CClock`/`CRunC` with `step` replaced by the formal state's `AsgSt`;
* `cRunCG_wit`: `CRunCF → CRunCG` on the witness's run;
* `T1RunsW` (`T1RunsG` with `w` as `CRunCF`), `T1RunsW.toT1RunsG`, `T1LocW`, `Remaining3LW`,
  `qaStatement_of_remaining3LW`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUGSep

open ImbrieModel PX PX.PW PX.FH PX.RS QPRun QPT1Def QPT1Price QPRLT1

variable {L : ℕ}

/-! ## 1. At a row witness -/

/-- **The completed half of `StepRest` on the witness's run**, at every clock, from `LegalRunHyp` and the
witness; the pending clause `book ⊆ base` of the clock's `InterOK` as input. -/
theorem stepRestC_runT {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) (k : ℕ)
    (hbb : ∀ q, ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k)).st.pend.entry q).book ⊆
      ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k)).st.pend.entry q).base) :
    StepRestC (F.Pr γ ω) (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k)) (H.trips k) := by
  obtain ⟨hu, hA, hμ, -⟩ := hW
  obtain ⟨hY, hS, hP, hε⟩ := QUDRSupp.hyp_pr hL hu
  have hμ' : SB.mask (F.n γ) ω = μ := hμ
  subst hμ'
  exact stepRestC_wPassC hA hS hP (GF.startM_fstartY hY 0 L (F.plus L))
    (GF.startS_fstartY hY 0 L (F.plus L)) (posIn_fstartY _ _ _ _ _ _ _)
    (GF.gd_diag_fstartY (F.plus L) hY hA hS hP rfl hε) k hbb

/-! ## 2. One run's clocks with only the formal state's `AsgSt` left -/

section Run
variable (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (H : Hist)

/-- **`QPLR.CClock` with `step` replaced by the formal state's `AsgSt`.** -/
structure CClockF (K Km : ℕ → Finset (Fin L)) (k : ℕ) : Prop where
  pass : QPLR.PassC par W (K k) (Km k) (FC.wRunC par W D ω o Y0 I1Geom.reg0 H k)
    (QPLR.fZ W D Y0 I1Geom.reg0 H k)
  interC : I1RLRun.InterOK (FC.wPassC par W (FC.wRunC par W D ω o Y0 I1Geom.reg0 H k))
  interF : I1RLRun.InterOK (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k))
  st' : AsgSt W.P (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k)) (H.trips k)

/-- **`QPLR.CRunC` with `CClockF`.** -/
structure CRunCF (K Km : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  mK : ∀ k, Km k ⊆ K k
  Km1 : ∀ k, K (k + 1) ⊆ Km k
  clock : ∀ k < N, CClockF par W D ω o Y0 H K Km k

end Run

/-- **The witness's run: `CRunCG` from `CRunCF`** (the completed state's fields from `stepRestC_runT`). -/
theorem cRunCG_wit {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) {K Km : ℕ → Finset (Fin L)} {N : ℕ}
    (h : CRunCF par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      K Km N) :
    CRunCG par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      K Km N :=
  ⟨h.mK, h.Km1, fun k hk => ⟨(h.clock k hk).pass, (h.clock k hk).interC, (h.clock k hk).interF,
    StepRest.of (stepRestC_runT hL hW k (h.clock k hk).interC.2) (h.clock k hk).st'⟩⟩

/-! ## 3. `T1Runs` with the witness's completed-state fields discharged -/

/-- **`T1RunsG` with the witness's run as `CRunCF`.** -/
structure T1RunsW (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop where
  w : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    CRunCF par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      (K L e j) (Km L e j) (j + 1)
  l : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    CRunCG par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      (K L e j) (Km L e j) (j + 1)
  iv : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k ≤ j + 1,
    QLRun.LocEq (K L e j k) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k)
  mid : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k < j + 1,
    QLRun.LocEq (Km L e j k)
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  margin : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k < j + 1,
    Margin (K L e j (k + 1)) (Km L e j k) (gk F.par k)

theorem T1RunsW.toT1RunsG {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)} (h : T1RunsW F par' γ K Km) :
    T1RunsG F par' γ K Km :=
  ⟨fun L e r ω H μ j hW => cRunCG_wit hL hW (h.w L e r ω H μ j hW), h.l, h.iv, h.mid, h.margin⟩

/-- **`QPLR.T1Loc` with `T1RunsW`.** -/
def T1LocW (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∃ K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L),
    T1RunsW F par' γ K Km ∧ QPLR.PrinRest F par' γ (fun L e j => K L e j j) ∧ QPLR.GateRest F par' γ Km

/-- **`QPLR.Remaining3L` with `t1loc` replaced by `T1LocW`.** -/
structure Remaining3LW (P : DisorderLaw) (q : QXFinal3.Par) : Prop where
  S_pos : 0 < q.S
  bx : ∀ γ, (QXFinal3.F3 P q).InRange γ →
    QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q)
  t2loc : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPLR.T2Loc (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ
  iso : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPCI.Reg.IsoHyp (QXFinal3.F3 P q) γ
  t1locW : ∀ γ, (QXFinal3.F3 P q).InRange γ → T1LocW (QXFinal3.F3 P q) q.par1 γ
  meas : ∀ γ, (QXFinal3.F3 P q).InRange γ → QXFinal3.Meas'' (QXFinal3.F3 P q) q.par1 γ
  dr : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPRLK.DRT1Hyp'' (QXFinal3.F3 P q) q.par1 γ QXFinal2.K1

theorem Remaining3LW.toRemaining3LG {P : DisorderLaw} {q : QXFinal3.Par} (h : Remaining3LW P q) :
    Remaining3LG P q := by
  refine ⟨h.S_pos, h.bx, h.t2loc, h.iso, fun γ hγ => ?_, h.meas, h.dr⟩
  obtain ⟨K, Km, hr, hp, hg⟩ := h.t1locW γ hγ
  exact ⟨K, Km, hr.toT1RunsG (QXFinal.legal_X P.densityBound hγ), hp, hg⟩

/-- **`QAStatement P` from `Remaining3LW`.** -/
theorem qaStatement_of_remaining3LW (P : DisorderLaw) {q : QXFinal3.Par} (h : Remaining3LW P q) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3LG P h.toRemaining3LG

end QUGSep
