import imbrie.QULeInter
import imbrie.QULbF3
import imbrie.QPRun
import imbrie.QLRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QULeRep · the witness's formal state on QULb's repaired route (worker QULe)

Round of 2026-12-07 19:00, item 3 (root locality), row `QULe`; log `QU_LE_log.md`.

QULb's repair of F0 (`QULbF3`: `GuardSepR`, `CClockFR`, `T1RunsWR`, `Remaining3LSR`) keeps, at every clock of
the witness's run, the formal-state fields `interF` and `st' : AsgStR … (Km k)`. Both follow from this
worker's results at every row witness: `st'` from `QULe.st'_runT` through `QULb.AsgStR.of` (the original
`AsgSt` is stronger than `AsgStR` at every `V`), `interF` from `QULe.interF_runT`.

* `cRunCFR_wit`: `QULb.CRunCFR` from `QULe.CRunCF3` (the clock with only `pass` and `interC`);
* `T1RunsWR3`, `T1RunsWR3.toT1RunsWR`, `T1LocWR3`, `Remaining3LSR3`, **`qaStatement_of_remaining3LSR3`**:
  QULb's repaired assembly with the witness's formal-state fields discharged. (Imports QULb's files as
  built at 19:25; if QULb changes `QULbF3`, this file has to be rebuilt.) -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULe

open ImbrieModel PX QPRun QLRun QPT1Def QPT1Price QPRLT1

variable {L : ℕ}

/-- **QULb's repaired witness clock from `pass` and `interC` alone** (at a row witness). -/
theorem cRunCFR_wit {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) {K Km : ℕ → Finset (Fin L)} {N : ℕ}
    (h : CRunCF3 par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      K Km N) :
    QULb.CRunCFR par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      K Km N :=
  ⟨h.mK, h.Km1, fun k hk => ⟨(h.clock k hk).pass, (h.clock k hk).interC,
    interF_runT hL hW k (h.clock k hk).interC,
    QULb.AsgStR.of (st'_runT hL hW k (h.clock k hk).interC.2) (Km k)⟩⟩

/-- **`QULb.T1RunsWR` with the witness's run as `CRunCF3`.** -/
structure T1RunsWR3 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop where
  w : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    CRunCF3 par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      (K L e j) (Km L e j) (j + 1)
  l : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    QULb.CRunCGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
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

theorem T1RunsWR3.toT1RunsWR {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)} (h : T1RunsWR3 F par' γ K Km) :
    QULb.T1RunsWR F par' γ K Km :=
  ⟨fun L e r ω H μ j hW => cRunCFR_wit hL hW (h.w L e r ω H μ j hW), h.l, h.iv, h.mid, h.margin⟩

/-- **`QULb.T1LocWR` with `T1RunsWR3`.** -/
def T1LocWR3 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∃ K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L),
    T1RunsWR3 F par' γ K Km ∧ QPLR.PrinRest F par' γ (fun L e j => K L e j j) ∧ QPLR.GateRest F par' γ Km

/-- **`QULb.Remaining3LSR` with `t1locW` replaced by `T1LocWR3`.** -/
structure Remaining3LSR3 (P : DisorderLaw) (q : QXFinal3.Par) : Prop where
  S_pos : 0 < q.S
  bx : ∀ γ, (QXFinal3.F3 P q).InRange γ →
    QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q)
  t2locG : ∀ γ, (QXFinal3.F3 P q).InRange γ → QULb.T2LocGR (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ
  iso : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPCI.Reg.IsoHyp (QXFinal3.F3 P q) γ
  t1locW3 : ∀ γ, (QXFinal3.F3 P q).InRange γ → T1LocWR3 (QXFinal3.F3 P q) q.par1 γ
  meas : ∀ γ, (QXFinal3.F3 P q).InRange γ → QXFinal3.Meas'' (QXFinal3.F3 P q) q.par1 γ
  dr : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPRLK.DRT1Hyp'' (QXFinal3.F3 P q) q.par1 γ QXFinal2.K1

theorem Remaining3LSR3.toRemaining3LSR {P : DisorderLaw} {q : QXFinal3.Par} (h : Remaining3LSR3 P q) :
    QULb.Remaining3LSR P q := by
  refine ⟨h.S_pos, h.bx, h.t2locG, h.iso, fun γ hγ => ?_, h.meas, h.dr⟩
  obtain ⟨K, Km, hr, hp, hg⟩ := h.t1locW3 γ hγ
  exact ⟨K, Km, hr.toT1RunsWR (QXFinal.legal_X P.densityBound hγ), hp, hg⟩

/-- **`QAStatement P` from `Remaining3LSR3`** (QULb's repaired route with the witness's formal-state
fields `st'`, `interF` of every clock discharged). -/
theorem qaStatement_of_remaining3LSR3 (P : DisorderLaw) {q : QXFinal3.Par} (h : Remaining3LSR3 P q) :
    ImbrieModel.QAStatement P :=
  QULb.qaStatement_of_remaining3LSR P h.toRemaining3LSR

end QULe
