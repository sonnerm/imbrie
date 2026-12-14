import imbrie.QULeF3
import imbrie.QPRun
import imbrie.QLRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.I1QRel
import imbrie.I1QOver

/-! # QULeInter · `CClockF.interF` from `CClockF.interC` along the run (worker QULe)

Round of 2026-12-07 19:00, item 3 (root locality), row `QULe`; log `QU_LE_log.md`.

`I1RLRun.InterOK` ((P2) and `book ⊆ base` of the pending records) reads metadata only. The run-level roster
identity (`QULe.sameRoster_run`) therefore carries it from the completed state after the pass to the formal
one, at every clock: the field `interF` of `QUGSepF3.CClockF` (and of `QULe.CClockF2`) follows from the
field `interC` of the same clock, at every row witness.

* `interOK_rIso`: `InterOK` is carried by a renaming of rosters;
* `interF_runT`: at a row witness, at every clock;
* `CClockF3`, `CRunCF3`, `T1RunsW3` (`CClockF` with only `pass` and `interC` left), `T1LocW3`,
  `Remaining3LW3`, **`qaStatement_of_remaining3LW3`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULe

open ImbrieModel PX PX.PW PX.FH QPRun QLRun QPT1Def QPT1Price QPRLT1 I1QRel I1QOver

variable {L : ℕ}

/-- **`InterOK` is carried by a renaming of rosters** ((P2) and `book ⊆ base` read only origins,
anchors, bookings and bases). -/
theorem interOK_rIso {Z Z' : GState L} (e : RIso Z Z') (h : I1RLRun.InterOK Z) :
    I1RLRun.InterOK Z' := by
  obtain ⟨W', rfl⟩ := GOver.exists_eq e.part_eq
  obtain ⟨x, -, -, -, -⟩ := RIso.exists_toO (W := GOver.of Z) (W' := W') e
  obtain ⟨⟨hiv, hsub, han⟩, hbb⟩ := h
  have hI : ∀ q, (W'.gs.ori (x.ep q)).I = (Z.ori q).I := fun q => by
    unfold GState.ori
    rw [x.orig, x.gI]
    rfl
  refine ⟨⟨fun q' => ?_, fun q' => ?_, fun q' => ?_⟩, fun q' => ?_⟩
  · obtain ⟨q, rfl⟩ := x.ep.surjective q'
    rw [hI]
    exact hiv q
  · obtain ⟨q, rfl⟩ := x.ep.surjective q'
    rw [hI, x.pbs]
    exact hsub q
  · obtain ⟨q, rfl⟩ := x.ep.surjective q'
    rw [hI, x.pan]
    exact han q
  · obtain ⟨q, rfl⟩ := x.ep.surjective q'
    rw [x.pbk, x.pbs]
    exact hbb q

/-- **`CClockF.interF` at a row witness, at every clock `k`**, from `CClockF.interC` of the same clock. -/
theorem interF_runT {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) (k : ℕ)
    (hC : I1RLRun.InterOK (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k))) :
    I1RLRun.InterOK (I1JPass.gpassF (WT F par' γ ω).P (QPLR.fZ (WT F par' γ ω) (F.D L)
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) I1Geom.reg0 H k)) := by
  obtain ⟨e'⟩ := (sameRoster_wit hL hW k).2
  exact interOK_rIso e' hC

section Run
variable (par : I1FRun.Params) (W : I1WRun.WPar) (D : RS.Diag L) (ω : Disorder) (o : ℤ)
  (Y0 : GState L) (H : Hist)

/-- **`QUGSepF3.CClockF` with only `pass` and `interC` left** (`st'` and `interF` discharged at the row
witnesses: `QULe.st'_runT`, `QULe.interF_runT`). -/
structure CClockF3 (K Km : ℕ → Finset (Fin L)) (k : ℕ) : Prop where
  pass : QPLR.PassC par W (K k) (Km k) (FC.wRunC par W D ω o Y0 I1Geom.reg0 H k)
    (QPLR.fZ W D Y0 I1Geom.reg0 H k)
  interC : I1RLRun.InterOK (FC.wPassC par W (FC.wRunC par W D ω o Y0 I1Geom.reg0 H k))

structure CRunCF3 (K Km : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  mK : ∀ k, Km k ⊆ K k
  Km1 : ∀ k, K (k + 1) ⊆ Km k
  clock : ∀ k < N, CClockF3 par W D ω o Y0 H K Km k

end Run

theorem cRunCF2_wit {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) {K Km : ℕ → Finset (Fin L)} {N : ℕ}
    (h : CRunCF3 par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      K Km N) :
    CRunCF2 par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      K Km N :=
  ⟨h.mK, h.Km1, fun k hk => ⟨(h.clock k hk).pass, (h.clock k hk).interC,
    interF_runT hL hW k (h.clock k hk).interC⟩⟩

/-- **`T1RunsW2` with the witness's run as `CRunCF3`.** -/
structure T1RunsW3 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop where
  w : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    CRunCF3 par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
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

theorem T1RunsW3.toT1RunsW2 {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)} (h : T1RunsW3 F par' γ K Km) :
    T1RunsW2 F par' γ K Km :=
  ⟨fun L e r ω H μ j hW => cRunCF2_wit hL hW (h.w L e r ω H μ j hW), h.l, h.iv, h.mid, h.margin⟩

/-- **`T1LocW2` with `T1RunsW3`.** -/
def T1LocW3 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∃ K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L),
    T1RunsW3 F par' γ K Km ∧ QPLR.PrinRest F par' γ (fun L e j => K L e j j) ∧ QPLR.GateRest F par' γ Km

/-- **`Remaining3LW2` with `t1locW2` replaced by `T1LocW3`.** -/
structure Remaining3LW3 (P : DisorderLaw) (q : QXFinal3.Par) : Prop where
  S_pos : 0 < q.S
  bx : ∀ γ, (QXFinal3.F3 P q).InRange γ →
    QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q)
  t2loc : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPLR.T2Loc (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ
  iso : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPCI.Reg.IsoHyp (QXFinal3.F3 P q) γ
  t1locW3 : ∀ γ, (QXFinal3.F3 P q).InRange γ → T1LocW3 (QXFinal3.F3 P q) q.par1 γ
  meas : ∀ γ, (QXFinal3.F3 P q).InRange γ → QXFinal3.Meas'' (QXFinal3.F3 P q) q.par1 γ
  dr : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPRLK.DRT1Hyp'' (QXFinal3.F3 P q) q.par1 γ QXFinal2.K1

theorem Remaining3LW3.toRemaining3LW2 {P : DisorderLaw} {q : QXFinal3.Par} (h : Remaining3LW3 P q) :
    Remaining3LW2 P q := by
  refine ⟨h.S_pos, h.bx, h.t2loc, h.iso, fun γ hγ => ?_, h.meas, h.dr⟩
  obtain ⟨K, Km, hr, hp, hg⟩ := h.t1locW3 γ hγ
  exact ⟨K, Km, hr.toT1RunsW2 (QXFinal.legal_X P.densityBound hγ), hp, hg⟩

/-- **`QAStatement P` from `Remaining3LW3`** (the witness's formal-state fields `st'`, `interF` of every
clock discharged). -/
theorem qaStatement_of_remaining3LW3 (P : DisorderLaw) {q : QXFinal3.Par} (h : Remaining3LW3 P q) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3LW2 P h.toRemaining3LW2

end QULe
