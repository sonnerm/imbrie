import imbrie.QUGCdRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QUGCbStmt
import imbrie.QUGCdStmt

/-! # QUGCdPair · two rules on one local run; the clauses of `ClockLoc` on admissible runs

Round of 2026-12-07 20:00, row `QUGCd`. Log: `imbrie/QU_GCD_log.md` §2.

For the induction over passes (`QUGCe`), which compares the local run at `F.D L` with the local run at
a rule `D'` (`QUGCbStmt.RingInertStmt`):

* `runLD_k`, `runLD_F`, **`regD_indep`**: the PX clock, the formal register and the register after the
  commits of every clock of the local run do not depend on the rule (`GF.kF_wRunC`, `decH_sorted`);
  so the two runs have the same new partition and the same new cells at every step;
* **`carry_congr_local`**: at a clock where both runs satisfy `QUGCdStmt.H1Step`, an operator supported
  on `X` is conjugated identically by the two steps as soon as the two rotations agree on every birth
  whose new cell meets `X` (`QUGCdStmt.carry_congr` across the two runs).

Non-vacuity of the reduction of `QUGCdRun`:
* **`clockLoc_of_admC`**: at every clock of every `AdmC` run (from a metadata start, `Sched`, `Valid`),
  given GF's support facts and the split diagonal at that clock, the clauses `QUGCdRun.ClockLoc` hold
  (via `QUGCdRun.opHo_of_opH` and `GF.opH_wRunC`); `clockLoc_upto` along such a run. So `ClockLoc` is
  satisfied on the witness's own run; on the local run it is the hypothesis.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUGCdPair

open MBL ImbrieModel PX PX.PW PX.RS PX.GF
open I1OpStep I1WRun QPRun QPT1Def QPT1Price QPRLT1 QUGCbStmt QUGCdStmt

variable {L : ℕ}

/-! ## 1. Two rules on the local run -/

section Pair
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}

/-- **The PX clock of the local run with any rule**: `j + 1` at clock `j`. -/
theorem runLD_k (D : Diag L) (x : coords e → ℝ) (j : ℕ) :
    (runLD F par' γ L e r D x j).Y.st.k = j + 1 := by
  unfold runLD FC.wRunPC
  rw [QPRLBox.clock_wRunC]
  have : (FC.fstartY (WT F par' γ (ofBox e x)).P (F.n γ) (maskL e r) (ofBox e x) 0 L
    (F.plus L)).st.k = 1 := rfl
  omega

/-- **The register of the local run with any rule** is the formal register of the local history. -/
theorem runLD_F (D : Diag L) (x : coords e → ℝ) (j : ℕ) :
    (runLD F par' γ L e r D x j).F = I1Geom.fReg (WT F par' γ (ofBox e x)).par (decH r.1) j :=
  (kF_wRunC (par := par') (W := WT F par' γ (ofBox e x)) (D := D) (ω := ofBox e x) (o := 0)
    (Y0 := FC.fstartY (WT F par' γ (ofBox e x)).P (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L))
    (F0 := I1Geom.reg0) (H := decH r.1) rfl rfl (decH_sorted r.1) j).2

/-- **The register after the commits does not depend on the rule.** -/
theorem regD_indep (D D' : Diag L) (x : coords e → ℝ) (j : ℕ) :
    regD F par' γ L e r D' x j = regD F par' γ L e r D x j := by
  simp only [regD, runLD_k, runLD_F]

/-- **(H1) across two rules: a record is changed only by the births whose new cell meets its
support.** At a clock where the local runs with the rules `D` and `D'` both satisfy `H1Step`, an
operator supported on `X` is conjugated identically by the two steps, as soon as the two rotations
agree on every birth whose new cell (common to both runs, `regD_indep`) meets `X`. -/
theorem carry_congr_local {D D' : Diag L} {x : coords e → ℝ} {j : ℕ}
    (h0 : H1Step F par' γ L e r D x j) (h1 : H1Step F par' γ L e r D' x j)
    {X : Finset (Fin L)} {A : Op L} (hA : MFI.SupportedOn X A)
    (hag : ∀ τ : TIx L (bsL r j),
      ((sPart L (regD F par' γ L e r D x j)).cell
          (sCell (regD F par' γ L e r D x j) (bsL r j) τ) ∩ X).Nonempty →
        sRot (F.Pr γ (ofBox e x)) D' (passD F par' γ L e r D' x j) (tC τ) (tB τ) =
          sRot (F.Pr γ (ofBox e x)) D (passD F par' γ L e r D x j) (tC τ) (tB τ)) :
    ((stepData (F.Pr γ (ofBox e x)) D' (passD F par' γ L e r D' x j) (regD F par' γ L e r D' x j)
        (bsL r j)).Tall : Op L) * A *
      star ((stepData (F.Pr γ (ofBox e x)) D' (passD F par' γ L e r D' x j)
        (regD F par' γ L e r D' x j) (bsL r j)).Tall : Op L) =
    ((stepData (F.Pr γ (ofBox e x)) D (passD F par' γ L e r D x j) (regD F par' γ L e r D x j)
        (bsL r j)).Tall : Op L) * A *
      star ((stepData (F.Pr γ (ofBox e x)) D (passD F par' γ L e r D x j)
        (regD F par' γ L e r D x j) (bsL r j)).Tall : Op L) := by
  have e1 := regD_indep (F := F) (par' := par') (γ := γ) (e := e) (r := r) D D' x j
  have hl1 : I1VFrame.BirthLoc (F.Pr γ (ofBox e x)) (passD F par' γ L e r D' x j)
      (regD F par' γ L e r D x j) (bsL r j) := by
    have := h1.bl
    rwa [e1] at this
  rw [e1]
  exact carry_congr (F.Pr γ (ofBox e x)) D (passD F par' γ L e r D x j) (regD F par' γ L e r D x j)
    (bsL r j) h0.bl hl1 hA hag

end Pair

/-! ## 2. `ClockLoc` holds on admissible runs (non-vacuity of the reduction) -/

section Adm
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- **At every clock of an `AdmC` run the clauses `ClockLoc` hold**, given GF's support facts and the
split diagonal at that clock: the register clauses by `I1Geom.Adm`, the assignment clauses by
`GF.opH_wRunC` and `QUGCdRun.opHo_of_opH`. -/
theorem clockLoc_of_admC (hA : AdmC par W D ω o Y0 F0 H) (hS : Sched W.P W.par) (hP : W.P.Valid)
    (hs : StartM W.P Y0 F0) {j : ℕ} (hR : SP2.RunSC par W D ω o Y0 F0 H j)
    (hD : SP2.diagC par W D ω o Y0 F0 H j) : QUGCdRun.ClockLoc par W D ω o Y0 F0 H j := by
  have hH := (adm_of_admC hA).1
  have hZ := SP2.pass_wRunC hH hs hR hD
  have hO := opH_wRunC hA hS hP hs j (SP2.suppC_of hZ)
  have hC := SP2.clockH_wRunC (par := par) (D := D) (ω := ω) (o := o) hH hs j
  have hOo := QUGCdRun.opHo_of_opH hC hO
  have hM := runM_wRunC (par := par) (D := D) (ω := ω) (o := o) hP hH hs j
  exact ⟨hC, SP2.cells_succ (par := par) (D := D) (ω := ω) (o := o) hH hs j, hM.pcoh,
    SP2.gcell_wRunC hH hs j, hD, hOo.CB, hOo.orig, hOo.opIn, hOo.one, hOo.G4, hOo.pendFin⟩

/-- **`ClockLoc` at every clock `< N` of an `AdmC` run** (GF SP2's hypotheses). -/
theorem clockLoc_upto (hA : AdmC par W D ω o Y0 F0 H) (hS : Sched W.P W.par) (hP : W.P.Valid)
    (hs : StartM W.P Y0 F0) (h0 : StartS Y0) (N : ℕ)
    (hD : ∀ j < N, SP2.diagC par W D ω o Y0 F0 H j) :
    ∀ j < N, QUGCdRun.ClockLoc par W D ω o Y0 F0 H j := fun j hj =>
  clockLoc_of_admC hA hS hP hs
    (SP2.runSC_upto hA hS hP hs h0.s h0.FA h0.herm h0.notab N hD j hj.le) (hD j hj)

end Adm

end QUGCdPair
