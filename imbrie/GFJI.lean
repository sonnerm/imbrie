import imbrie.DTRun
import imbrie.GFSP2Defs
import imbrie.GFStart

/-!
# GFJI · the joint induction: `OpH`, DT2 and `SuppC` at every clock of `wRunC` (GF round, item JI)

Work order: `GF_workorder.md` §JI. Log: `GF_JI_log.md`.

**Hypothesis list** (the union of the three ingredients' hypotheses, nothing about the run):

* `GFOp.opH_wRunC`: `AdmC`, `Sched W.P W.par`, `W.P.Valid`, `StartM W.P Y0 F0`; `SuppC` at the clock.
* `GFSP2Defs.suppC_wRunC`: the same and `StartS Y0`; `SplitDiagC` at the clocks `≤ N`.
* `DTRun.diagAll_uptoC`: `par.ϑ = W.ϑ`, `0 ≤ W.P.ε`, `I1Geom.Adm W.par H` (from `adm_of_admC`),
  `StartH Y0 F0`, `FBf Y0.st (cc F0)`; `OpH` at the clocks `< N`.

Chain at clock `N`: `OpH (< N) ⇒ DiagAll (≤ N)` (DT2) `⇒ SplitDiagC (≤ N)` (`gd_diag_of_diagAll`)
`⇒ SuppC N` (SP2) `⇒ OpH N` (`opH_wRunC`).

Statements:

```lean
theorem opH_diag_wRunC (hA : AdmC par W D ω o Y0 F0 H) (hS : Sched W.P W.par) (hP : W.P.Valid)
    (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε)
    (hs : StartM W.P Y0 F0) (h0 : StartS Y0) (hH : StartH Y0 F0) (hB : I1VFrame.FBf Y0.st (I1OpStep.cc F0)) :
    ∀ j, OpH W (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (wRunC par W D ω o Y0 F0 H j).F
        (birthsAt H j) ∧ DiagAll par (wRunC par W D ω o Y0 F0 H j)
theorem gd_diag_wRunC (same hypotheses) : ∀ j, SplitDiagC par W D ω o Y0 F0 H j

theorem startH_fstartY (h : HypY P rp n C ω) (o : ℤ) (L : ℕ) (plus : Config L) :
    StartH (fstartY P n (SB.mask n ω) ω o L plus) I1Geom.reg0

-- at the canonical start, `Y0 := fstartY W.P n (SB.mask n ω) ω o L plus`, `F0 := I1Geom.reg0`:
theorem opH_diag_fstartY (hY : HypY W.P rp n C ω) (hA : AdmC par W D ω o Y0 F0 H)
    (hS : Sched W.P W.par) (hP : W.P.Valid) (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε) : ∀ j, OpH … ∧ DiagAll …
theorem gd_diag_fstartY (same) : ∀ j, SplitDiagC par W D ω o Y0 F0 H j
```
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.GF

open MBL ImbrieModel PX.PW PX.RS PX.FC PX.DT
open Birth.Stage (Numerics)

variable {L : ℕ}

section General
variable {par : I1FRun.Params} {W : I1WRun.WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- `OpH` at every clock `< N`, by induction on `N`. -/
theorem opH_lt_wRunC (hA : AdmC par W D ω o Y0 F0 H) (hS : Sched W.P W.par) (hP : W.P.Valid)
    (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε)
    (hs : StartM W.P Y0 F0) (h0 : StartS Y0) (hH : I1TAdmRun.StartH Y0 F0) (hB : I1VFrame.FBf Y0.st (I1OpStep.cc F0)) :
    ∀ N, ∀ j < N, I1TAdmOp.OpH W (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (wRunC par W D ω o Y0 F0 H j).F
        (I1OpRun.birthsAt H j) := by
  intro N
  induction N with
  | zero => intro j hj; omega
  | succ N ih =>
    have hD : ∀ j ≤ N, SplitDiagC par W D ω o Y0 F0 H j := fun j hj =>
      gd_diag_of_diagAll (diagAll_uptoC hϑ hε (adm_of_admC hA).1 hH hB N ih j hj)
    have hN := opH_wRunC hA hS hP hs N (suppC_wRunC hA hS hP hs h0 N hD N le_rfl)
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact ih j h
    · subst h; exact hN

/-- **JI. `OpH` and DT2 at every clock of `wRunC`.** -/
theorem opH_diag_wRunC (hA : AdmC par W D ω o Y0 F0 H) (hS : Sched W.P W.par) (hP : W.P.Valid)
    (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε)
    (hs : StartM W.P Y0 F0) (h0 : StartS Y0) (hH : I1TAdmRun.StartH Y0 F0) (hB : I1VFrame.FBf Y0.st (I1OpStep.cc F0)) :
    ∀ j, I1TAdmOp.OpH W (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (wRunC par W D ω o Y0 F0 H j).F
        (I1OpRun.birthsAt H j) ∧ DiagAll par (wRunC par W D ω o Y0 F0 H j) := fun j =>
  ⟨opH_lt_wRunC hA hS hP hϑ hε hs h0 hH hB (j + 1) j (Nat.lt_succ_self j),
    diagAll_uptoC hϑ hε (adm_of_admC hA).1 hH hB j
      (opH_lt_wRunC hA hS hP hϑ hε hs h0 hH hB j) j le_rfl⟩

/-- **JI, corollary. `gd_diag` (`SplitDiagC`) at every clock of `wRunC`.** -/
theorem gd_diag_wRunC (hA : AdmC par W D ω o Y0 F0 H) (hS : Sched W.P W.par) (hP : W.P.Valid)
    (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε)
    (hs : StartM W.P Y0 F0) (h0 : StartS Y0) (hH : I1TAdmRun.StartH Y0 F0) (hB : I1VFrame.FBf Y0.st (I1OpStep.cc F0)) :
    ∀ j, SplitDiagC par W D ω o Y0 F0 H j := fun j =>
  gd_diag_of_diagAll (opH_diag_wRunC hA hS hP hϑ hε hs h0 hH hB j).2

end General

/-- **T5's `StartH` at the canonical start at the rule's mask**, under `HypY` (as `DT.startH_y0A`,
with `startY_inv_of` in place of the rule's run invariant). -/
theorem startH_fstartY {P : Params} {rp : PP.RegParams} {n : Numerics} {C : ℝ} {ω : Disorder}
    (h : HypY P rp n C ω) (o : ℤ) (L : ℕ) (plus : Config L) :
    I1TAdmRun.StartH (fstartY P n (SB.mask n ω) ω o L plus) I1Geom.reg0 := by
  have hM := startM_fstartY h o L plus
  have hS := startS_fstartY h o L plus
  have hW := (startY_inv_of h o L plus).inv.wf
  have e := strip_startY P n ω o L rp plus
  refine ⟨hM.k, hM.reg, hS.FA, ?_, hS.herm, fun c => ⟨c, Partition.single_cell c⟩, hS.notab⟩
  rw [← e]
  exact fun j => hW.j9.diag j

section Canon
variable {par : I1FRun.Params} {W : I1WRun.WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {H : I1Hist.Hist}
  {rp : PP.RegParams} {n : Numerics} {C : ℝ} (plus : Config L)

/-- **JI at the canonical start**: `OpH` and DT2 at every clock of `wRunC` of every `AdmC` history from
`fstartY`, under the parameter hypotheses only. -/
theorem opH_diag_fstartY (hY : HypY W.P rp n C ω)
    (hA : AdmC par W D ω o (fstartY W.P n (SB.mask n ω) ω o L plus) I1Geom.reg0 H)
    (hS : Sched W.P W.par) (hP : W.P.Valid) (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε) :
    ∀ j, I1TAdmOp.OpH W (wPassC par W (wRunC par W D ω o (fstartY W.P n (SB.mask n ω) ω o L plus) I1Geom.reg0 H j))
        (wRunC par W D ω o (fstartY W.P n (SB.mask n ω) ω o L plus) I1Geom.reg0 H j).F (I1OpRun.birthsAt H j) ∧
      DiagAll par (wRunC par W D ω o (fstartY W.P n (SB.mask n ω) ω o L plus) I1Geom.reg0 H j) :=
  opH_diag_wRunC hA hS hP hϑ hε (startM_fstartY hY o L plus) (startS_fstartY hY o L plus)
    (startH_fstartY hY o L plus) (I1VAlong.FBf_of_gates_one _ _ fun _ => rfl)

/-- **`gd_diag` at every clock of `wRunC` from the canonical start**, no per-clock hypothesis. -/
theorem gd_diag_fstartY (hY : HypY W.P rp n C ω)
    (hA : AdmC par W D ω o (fstartY W.P n (SB.mask n ω) ω o L plus) I1Geom.reg0 H)
    (hS : Sched W.P W.par) (hP : W.P.Valid) (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε) :
    ∀ j, SplitDiagC par W D ω o (fstartY W.P n (SB.mask n ω) ω o L plus) I1Geom.reg0 H j :=
  fun j => gd_diag_of_diagAll (opH_diag_fstartY plus hY hA hS hP hϑ hε j).2

end Canon

end PX.GF
