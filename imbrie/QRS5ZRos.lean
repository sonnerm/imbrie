import imbrie.QUGCfRun
import imbrie.QUSvAsg
import imbrie.I1WRun
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QUO2aRun
import imbrie.QUGCfStep
import imbrie.I1QRel

/-! # QRS5ZRos · the roster identity along a PROVIDER run, and `GuardSepZ` of a provider's pass state

Round of 2026-12-09, item S5Z, prefix `QRS5Z`. Log: `imbrie/QR_S5Z_log.md`.

* **`sameRoster_runR`**: along `QUO2aRun.wRunR` (any rotations, any table modes) and the formal run
  `QPLR.fZ` from the same start, at every clock, before and after the pass: the same roster up to renaming
  (`QULe.sameRoster_run` for providers; the provider's step is the rule's step with other operator values,
  `QUGCfStep.outT_eq`, and a roster does not see operators).
* **`gs_prov`**: `GuardSepZ` of the completed pass of a provider run state, from the metadata assignment
  `QULh.AsgMR` of the FORMAL pass state (provider independent) and the register's `ClockH`
  (`QULhAsg`/`QUZi.gs_loc`'s last step with the renaming of the provider). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP

namespace QRS5Z

open I1WRun I1OpStep I1OpRun PX.FC QUO2aRun QUGCfStep I1QRel

variable {L : ℕ}

section Run
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ}
  {Y0 : GState L} {F0 : PP.Reg} {H : I1Hist.Hist} {R : Prov L} {cn : TabMode}

/-- The roster view does not see operator values. -/
theorem rosterView_reval (Y : GState L) (fa : Y.st.aIdx → Op L) (fo : Y.st.ord.idx → Op L)
    (fp : Y.st.pend.idx → Op L) (fg : Fin Y.st.part.n → unitaryGroup (Config L) ℂ) :
    I1ZDefs.rosterView (reval Y fa fo fp fg) = I1ZDefs.rosterView Y := rfl

/-- **The pass of one clock** (as `QULe.sameRoster_mid_of`, at ANY state). -/
theorem sameRoster_mid {x : WSt L} (hP : W.P.Valid) (hgf : I1QPass.PendGF Y0.st) (j : ℕ)
    (h : SameRoster x.Y (QPLR.fZ W D Y0 F0 H j)) :
    SameRoster (wPassC par W x) (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)) := by
  obtain ⟨e⟩ := h
  have hZ : I1QPass.PendGF (QPLR.fZ W D Y0 F0 H j).st :=
    I1JRun.pendGF_runF hP D _ Y0 _ H hgf j
  have hC := QULe.pendGF_of_rIso e hZ
  exact sameRoster_equivalence.trans (QULe.sameRoster_wPassC par W _ hP hC)
    (I1JIso.gpassF_sameRoster e (I1QNat.SameMeta.refl W.P) hP hC)

/-- **The roster identity between a provider run and the formal run**, at every clock, before and after
the pass. -/
theorem sameRoster_runR (hk : Y0.st.k = 1) (hs : H.Pairwise (fun β β' => β.k ≤ β'.k))
    (hP : W.P.Valid) (hgf : I1QPass.PendGF Y0.st) (j : ℕ) :
    SameRoster (wRunR par W R cn ω o Y0 F0 H j).Y (QPLR.fZ W D Y0 F0 H j) ∧
      SameRoster (wPassC par W (wRunR par W R cn ω o Y0 F0 H j))
        (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)) := by
  induction j with
  | zero =>
    have h0 : SameRoster (wRunR par W R cn ω o Y0 F0 H 0).Y (QPLR.fZ W D Y0 F0 H 0) :=
      sameRoster_of_eq rfl
    exact ⟨h0, sameRoster_mid hP hgf 0 h0⟩
  | succ j ih =>
    have h1 : SameRoster (wRunR par W R cn ω o Y0 F0 H (j + 1)).Y (QPLR.fZ W D Y0 F0 H (j + 1)) := by
      obtain ⟨e⟩ := ih.2
      have hR : FH.Reg.cc (wRunR par W R cn ω o Y0 F0 H (j + 1)).F =
          FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1) := by
        rw [(QUGCfRun.wRunR_FK par W ω o Y0 F0 H R cn D (j + 1)).1]
        exact QPLR.wRunC_cc par W D ω o Y0 F0 H hk hs (j + 1)
      have h1 := I1QStep.step_sameRoster e (I1QNat.SameMeta.refl W.P) D D (FH.Hist.trips H j)
        (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1))
        (wRunR par W R cn ω o Y0 F0 H (j + 1)).F
        (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)).toReg
      have eL : I1ZDefs.rosterView (FH.stripW (wRunR par W R cn ω o Y0 F0 H (j + 1)).Y) =
          I1ZDefs.rosterView (FH.stripW (FH.opData W.P D (wPassC par W (wRunR par W R cn ω o Y0 F0 H j))
            (FH.Hist.trips H j) (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1))
            (wRunR par W R cn ω o Y0 F0 H (j + 1)).F).out) := by
        rw [← hR]
        have e := outT_eq W.P D (wPassC par W (wRunR par W R cn ω o Y0 F0 H j))
          (cc (commitBs (cfg W.par (wRunR par W R cn ω o Y0 F0 H j).Y.st.k)
            (wRunR par W R cn ω o Y0 F0 H j).F (birthsAt H j))) (birthsAt H j)
          (fun c => R j c (wPassC par W (wRunR par W R cn ω o Y0 F0 H j)))
          (fun c => cn j c)
        exact (congrArg I1ZDefs.rosterView e).trans (rosterView_reval _ _ _ _ _)
      have e2 := sameRoster_of_eq eL
      exact QULe.sameRoster_of_stripW (sameRoster_equivalence.trans e2 h1)
    exact ⟨h1, sameRoster_mid hP hgf (j + 1) h1⟩

/-- **`GuardSepZ` of the completed pass of ANY provider run state**, from the metadata assignment of the
FORMAL pass state (`QULh.AsgMR`, provider independent) and the register's `ClockH`: the assignment clauses
are names-only, carried along the roster identity `sameRoster_runR`. -/
theorem gs_provR (hk : Y0.st.k = 1) (hs : H.Pairwise (fun β β' => β.k ≤ β'.k))
    (hP : W.P.Valid) (hgf : I1QPass.PendGF Y0.st) (j : ℕ) {V : Finset (Fin L)}
    (hA : QULh.AsgMR W.P (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)) (birthsAt H j) V)
    (hC : I1TStep.ClockH (wRunR par W R cn ω o Y0 F0 H j).F (birthsAt H j)) :
    QUSv.GuardSepZ W.P (wPassC par W (wRunR par W R cn ω o Y0 F0 H j)) (birthsAt H j) V := by
  obtain ⟨e⟩ := (sameRoster_runR (par := par) (W := W) (D := D) (ω := ω) (o := o) (R := R) (cn := cn)
    (F0 := F0) hk hs hP hgf j).2
  exact QUSv.GuardSepZ.of_asgMR (hA.rIso e.symm) hC

end Run

end QRS5Z
