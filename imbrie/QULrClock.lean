import imbrie.QULrAsg
import imbrie.QUSurForm
import imbrie.QULhL
import imbrie.QPRun
import imbrie.I1RLDefs
import imbrie.QLRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QULrClock · the clock of the LOCAL run with the reach of atoms only (worker QULr)

Round of 2026-12-07 (after UPDATE 22:25); log `QU_LR_log.md`.

QULh's `cClockGR_loc` (and `cClockGR_loc'`, which `QUFinPKB.locRestR_of_post` calls) read the reach
`QULh.Reach (Km k) (A k)` of the local formal state after the pass ONLY through `QULh.asgMR_of_agree`. Here
the same clock from the reach of ATOMS only (`ReachAtom`), the pending half replaced by the local (G4):

* **`g4F_loc`**: (G4) on the local FORMAL state after the pass of clock `k ≤ j` (sample `QPLR.wL e ω`, rule
  `F.D L`), at every birth of the local history with `B` meeting the volume: QUSur's `g4_loc` (completed
  state) carried by the roster renaming `QUSur.rIso_loc` (no admissibility, no operator input);
* `LocInA` (QULh's `LocIn` with `reach : ReachAtom`), **`cClockGR_locA`** (QULh's `cClockGR_loc` with
  `asgMR_of_agreeA` and `g4F_loc`);
* `LocInA'` (without `midL`), **`cClockGR_locA'`** (QULh's `cClockGR_loc'`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULr

open MBL ImbrieModel PX PX.PW PX.FH PX.RS PX.RP QPRun I1RLDefs QLRun
open QPT1Def QPT1Price QPRLT1

variable {L : ℕ}

section Loc
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **(G4) on the local FORMAL state after the pass of clock `k ≤ j`**: the base of a pending record assigned
to a birth of the local history (with `B` meeting the volume) lies in `clip B`. QUSur's `g4_loc` (local
completed state) through the roster renaming between the two states after the pass (`QUSur.rIso_loc`). -/
theorem g4F_loc {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    {k : ℕ} (hk : k < j + 1) :
    ∀ c ∈ (decH r.1).trips k, (clip L c.2.1).Nonempty → ∀ q,
      AsgPend (F.Pr γ (QPLR.wL e ω))
        (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
          (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k)) c.1 q →
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
          (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k)).st.part.phys
        ((I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
          (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k)).st.pend.entry q).base ⊆ clip L c.2.1 := by
  intro c hc hB q hq
  obtain ⟨i, hi⟩ := List.get_of_mem hc
  have hi' : (I1OpRun.birthsAt (decH r.1) k).get i = c := hi
  let τ : I1OpStep.TIx L (I1OpRun.birthsAt (decH r.1) k) := ⟨i, by rw [hi']; exact hB⟩
  have eC : I1OpStep.tC τ = c.1 := by
    show ((I1OpRun.birthsAt (decH r.1) k).get i).1 = c.1
    rw [hi']
  have eB : I1OpStep.tB τ = c.2.1 := by
    show ((I1OpRun.birthsAt (decH r.1) k).get i).2.1 = c.2.1
    rw [hi']
  obtain ⟨e'⟩ := QUSur.rIso_loc (par' := par') (r := r) hL (F.D L) (QPT2Moment.sample (coords e) ω) k
  obtain ⟨q0, rfl⟩ := e'.ep.surjective q
  have hq0 : AsgPend (F.Pr γ (QPLR.wL e ω))
      (QUSur.formD F par' γ L e r (F.D L) (QPT2Moment.sample (coords e) ω) k) (I1OpStep.tC τ) (e'.ep q0) := by
    rw [eC]
    exact hq
  have h := QUSur.g4_loc hL hW (F.D L) (QPT2Moment.sample (coords e) ω) (t := k) (by omega) τ q0
    ((QULe.asgPend_rIso e' rfl _ q0).1 hq0)
  have h2 : (QUSur.formD F par' γ L e r (F.D L) (QPT2Moment.sample (coords e) ω) k).st.part.phys
      ((QUSur.formD F par' γ L e r (F.D L) (QPT2Moment.sample (coords e) ω) k).st.pend.entry
        (e'.ep q0)).base ⊆ clip L c.2.1 := by
    rw [(I1RLDefs.rPendBook e' q0).2, ← eB]
    exact h
  exact h2

/-- **The per-clock inputs of the local clock `k`** with the reach of ATOMS only (QULh's `LocIn` with
`reach : ReachAtom`). -/
structure LocInA (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (K Km A : ℕ → Finset (Fin L)) (k : ℕ) : Prop where
  pass : QPLR.PassC par' (WT F par' γ (QPLR.wL e ω)) (K k) (Km k)
    (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) k)
    (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) k)
  agree : LocEq (A k)
    (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
    (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  reach : ReachAtom (Km k) (A k)
    (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  midL : LocEq (Km k)
    (FC.wPassC par' (WT F par' γ (QPLR.wL e ω))
      (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k))
    (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  outF : QULh.SuppOut (A k)
    (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  outC : QULh.SuppOut (Km k)
    (FC.wPassC par' (WT F par' γ (QPLR.wL e ω))
      (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k))

/-- **The clock `k ≤ j` of the local run, `QULb.CClockGR`, from `LocInA`**: QULh's `cClockGR_loc` with the
reach of atoms only; the pending records assigned to a birth lie in its guard by the local (G4). -/
theorem cClockGR_locA {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    {K Km A : ℕ → Finset (Fin L)} {k : ℕ} (hk : k < j + 1) (h : LocInA F par' γ L e r ω H μ K Km A k) :
    QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      K Km k := by
  have iF := QULh.interF_loc (par' := par') hL hW hk
  have iC := QULh.interC_loc (par' := par') hL hW hk
  obtain ⟨e'⟩ := (QULh.sameRoster_loc (par' := par') (e := e) (r := r) (ω := ω) hL k).2
  -- the assignment clauses on the local formal state, then on the completed one
  have hMF : QULh.AsgMR (F.Pr γ (QPLR.wL e ω))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k)) ((decH r.1).trips k) (Km k) :=
    asgMR_of_agreeA h.agree iF h.reach (QULh.a0_loc hW k) (g4F_loc hL hW hk)
      (fun c hc hB => QULh.asgM_formal_runT hL hW k c (QULh.trips_loc hW hc) hB)
  have hMC := hMF.rIso e'.symm
  -- the supports: witness's formal state → local formal state (on `A k`) → local completed state (on `Km k`)
  have hsw := QULh.sinv_formal_runT (par' := par') (e := e) (r := r) (μ := μ) hL hW k
  have hapw := QULe.aop_pop_runT (par' := par') (e := e) (r := r) hL hW k
  have aopF := QULh.aop_of_locEq h.agree hapw.1 h.outF.atom
  have psupF := QULh.psup_of_locEq h.agree iF.1 (fun q => (hsw.pend q).1) h.outF.base
  have osupF := QULh.osup_of_locEq h.agree (fun i => (hsw.ord i).1) h.outF.ord
  have hm' := LocEq.symm h.midL
  have aopC := QULh.aop_of_locEq hm' aopF h.outC.atom
  have psupC := QULh.psup_of_locEq hm' iC.1 psupF h.outC.base
  have osupC := QULh.osup_of_locEq hm' osupF h.outC.ord
  exact ⟨h.pass, iC, iF, ⟨osupC, psupC, hMC.toAsgStR aopC (QULh.pop_of_psup psupC),
    hMF.toAsgStR aopF (QULh.pop_of_psup psupF)⟩⟩

/-- **`LocInA` without `midL`** (which QULh's `midL_of` derives from the local clocks below `k`). -/
structure LocInA' (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (K Km A : ℕ → Finset (Fin L)) (k : ℕ) : Prop where
  pass : QPLR.PassC par' (WT F par' γ (QPLR.wL e ω)) (K k) (Km k)
    (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) k)
    (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) k)
  agree : LocEq (A k)
    (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
    (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  reach : ReachAtom (Km k) (A k)
    (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  outF : QULh.SuppOut (A k)
    (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  outC : QULh.SuppOut (Km k)
    (FC.wPassC par' (WT F par' γ (QPLR.wL e ω))
      (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k))

/-- **The local clock `k` inside the joint induction** (QULh's `cClockGR_loc'`) with the reach of atoms only:
from the local clocks below `k`, `LocInA'` at `k`, the nesting of the families and the guard margin. -/
theorem cClockGR_locA' {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    {K Km A : ℕ → Finset (Fin L)} (hmK : ∀ k, Km k ⊆ K k) (hKm1 : ∀ k, K (k + 1) ⊆ Km k)
    (hm : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k)) {k : ℕ} (hk : k < j + 1)
    (hbelow : ∀ k' < k, QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      K Km k')
    (h : LocInA' F par' γ L e r ω H μ K Km A k) :
    QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      K Km k :=
  cClockGR_locA hL hW hk ⟨h.pass, h.agree, h.reach, QULh.midL_of hW hmK hKm1 hm hk hbelow h.pass, h.outF,
    h.outC⟩

end Loc

end QULr
