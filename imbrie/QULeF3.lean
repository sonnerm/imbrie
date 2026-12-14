import imbrie.QULeSupp
import imbrie.QPRun
import imbrie.QLRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QUGSepF3

/-! # QULeF3 · `CClockF.st'` at `F3` at every clock; `T1RunsW` without it (worker QULe)

Round of 2026-12-07 19:00, item 3 (root locality), row `QULe`; log `QU_LE_log.md`.

At a row witness of a family with `FC.LegalRunHyp (F.P γ)` (true on the range of `F3`,
`QXFinal.legal_X`), the formal state's `AsgSt` (`QUGSepF3.CClockF.st'`) holds at every clock `k`, given
the clock's pending clause `book ⊆ base` on the completed state (`CClock.interC.2`, a field that stays):

* `asg`: `QULe.asg_formal_runT` (the completed state's `asg` in metadata form, carried by the run-level
  roster identity);
* `aop`, `pop`: `QULe.aop_pop_runT` (the support invariant along `opRunF`).

Hence `CClockF` without `st'` (`CClockF2`, `CRunCF2`), `T1RunsW2`, `T1LocW2`, `Remaining3LW2` and
**`qaStatement_of_remaining3LW2`**: `QUGSepF3.qaStatement_of_remaining3LW` with the field `st'` of every
clock of the witness's run discharged. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULe

open ImbrieModel PX PX.PW PX.FH QPRun QLRun
open QPT1Def QPT1Price QPRLT1

variable {L : ℕ}

/-! ## 1. The formal state's `AsgSt` at a row witness -/

/-- **`CClockF.st'` at a row witness, at every clock `k`**, from `LegalRunHyp` and the pending clause
`book ⊆ base` of the completed state after the pass of clock `k`. -/
theorem st'_runT {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) (k : ℕ)
    (hbb : ∀ q, ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k)).st.pend.entry q).book ⊆
      ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k)).st.pend.entry q).base) :
    QUGSep.AsgSt (WT F par' γ ω).P
      (I1JPass.gpassF (WT F par' γ ω).P (QPLR.fZ (WT F par' γ ω) (F.D L)
        (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) I1Geom.reg0 H k)) (H.trips k) :=
  ⟨asg_formal_runT hL hW k hbb, (aop_pop_runT hL hW k).1, (aop_pop_runT hL hW k).2⟩

/-! ## 2. One run's clocks without `st'` -/

section Run
variable (par : I1FRun.Params) (W : I1WRun.WPar) (D : RS.Diag L) (ω : Disorder) (o : ℤ)
  (Y0 : GState L) (H : Hist)

/-- **`QUGSepF3.CClockF` without `st'`**: the pass and `InterOK` on both intermediate states. -/
structure CClockF2 (K Km : ℕ → Finset (Fin L)) (k : ℕ) : Prop where
  pass : QPLR.PassC par W (K k) (Km k) (FC.wRunC par W D ω o Y0 I1Geom.reg0 H k)
    (QPLR.fZ W D Y0 I1Geom.reg0 H k)
  interC : I1RLRun.InterOK (FC.wPassC par W (FC.wRunC par W D ω o Y0 I1Geom.reg0 H k))
  interF : I1RLRun.InterOK (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k))

/-- **`QUGSepF3.CRunCF` with `CClockF2`.** -/
structure CRunCF2 (K Km : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  mK : ∀ k, Km k ⊆ K k
  Km1 : ∀ k, K (k + 1) ⊆ Km k
  clock : ∀ k < N, CClockF2 par W D ω o Y0 H K Km k

end Run

/-- **The witness's run: `CRunCF` from `CRunCF2`** (`st'` from `st'_runT` and the clock's `interC`). -/
theorem cRunCF_wit {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) {K Km : ℕ → Finset (Fin L)} {N : ℕ}
    (h : CRunCF2 par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      K Km N) :
    QUGSep.CRunCF par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      K Km N :=
  ⟨h.mK, h.Km1, fun k hk => ⟨(h.clock k hk).pass, (h.clock k hk).interC, (h.clock k hk).interF,
    st'_runT hL hW k (h.clock k hk).interC.2⟩⟩

/-! ## 3. `T1RunsW` without `st'`, and the reduced assembly -/

/-- **`QUGSepF3.T1RunsW` with the witness's run as `CRunCF2`** (no formal-state field). -/
structure T1RunsW2 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop where
  w : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    CRunCF2 par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      (K L e j) (Km L e j) (j + 1)
  l : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    QUGSep.CRunCG par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      (K L e j) (Km L e j) (j + 1)
  iv : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k ≤ j + 1,
    LocEq (K L e j k) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k)
  mid : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k < j + 1,
    LocEq (Km L e j k)
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  margin : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k < j + 1,
    QUGSep.Margin (K L e j (k + 1)) (Km L e j k) (QUGSep.gk F.par k)

theorem T1RunsW2.toT1RunsW {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)} (h : T1RunsW2 F par' γ K Km) :
    QUGSep.T1RunsW F par' γ K Km :=
  ⟨fun L e r ω H μ j hW => cRunCF_wit hL hW (h.w L e r ω H μ j hW), h.l, h.iv, h.mid, h.margin⟩

/-- **`QUGSepF3.T1LocW` with `T1RunsW2`.** -/
def T1LocW2 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∃ K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L),
    T1RunsW2 F par' γ K Km ∧ QPLR.PrinRest F par' γ (fun L e j => K L e j j) ∧ QPLR.GateRest F par' γ Km

/-- **`QUGSepF3.Remaining3LW` with `t1locW` replaced by `T1LocW2`.** -/
structure Remaining3LW2 (P : DisorderLaw) (q : QXFinal3.Par) : Prop where
  S_pos : 0 < q.S
  bx : ∀ γ, (QXFinal3.F3 P q).InRange γ →
    QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q)
  t2loc : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPLR.T2Loc (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ
  iso : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPCI.Reg.IsoHyp (QXFinal3.F3 P q) γ
  t1locW2 : ∀ γ, (QXFinal3.F3 P q).InRange γ → T1LocW2 (QXFinal3.F3 P q) q.par1 γ
  meas : ∀ γ, (QXFinal3.F3 P q).InRange γ → QXFinal3.Meas'' (QXFinal3.F3 P q) q.par1 γ
  dr : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPRLK.DRT1Hyp'' (QXFinal3.F3 P q) q.par1 γ QXFinal2.K1

theorem Remaining3LW2.toRemaining3LW {P : DisorderLaw} {q : QXFinal3.Par} (h : Remaining3LW2 P q) :
    QUGSep.Remaining3LW P q := by
  refine ⟨h.S_pos, h.bx, h.t2loc, h.iso, fun γ hγ => ?_, h.meas, h.dr⟩
  obtain ⟨K, Km, hr, hp, hg⟩ := h.t1locW2 γ hγ
  exact ⟨K, Km, hr.toT1RunsW (QXFinal.legal_X P.densityBound hγ), hp, hg⟩

/-- **`QAStatement P` from `Remaining3LW2`** (`QUGSepF3.qaStatement_of_remaining3LW` with the formal
state's `AsgSt` of every clock of the witness's run discharged). -/
theorem qaStatement_of_remaining3LW2 (P : DisorderLaw) {q : QXFinal3.Par} (h : Remaining3LW2 P q) :
    ImbrieModel.QAStatement P :=
  QUGSep.qaStatement_of_remaining3LW P h.toRemaining3LW

end QULe
