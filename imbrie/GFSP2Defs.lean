import imbrie.FCHyp
import imbrie.GFSP2Run
import imbrie.I1MRun
import imbrie.I1VAlong

/-!
# GFSP2Defs · the support clauses `SuppC` along `wRunC` at a general `AdmC` history (GF round, item SP2)

Work order: `GF_workorder.md` §SP, part SP2. Log: `GF_SP2_log.md`.

**Status: proved** (after the maintainer accepted `hD`, `GF_workorder.md` "SP2 amended"). The
support invariant is not carried through the completed pass without the diagonality of the corrected
split at the clock of the pass (DT's `gd_diag`, DT2): the bare buffer (J5) of the new ordinary records
whose seed is the split (`.diag`, `.off`) needs it (`GF_SP2_log.md` §2). The statements carry it as
`SplitDiagC` (hypothesis `hD`); DT supplies it (`DTRun.diagAll_uptoC` with `DT.gd_diag_of_diagAll`) in the joint induction JI.
Proofs: `GFSP2Pass` (the pass), `GFSP2Split` (the split's support without a cover), `GFSP2Run` (the
induction, with the definitions unfolded to avoid an import cycle).

Definitions:

* **`StartS Y0`**: the support start: T7's support invariant `I1MPass.SInv`, (F-a), W12 and no table at
  the start state (the operator half of T5's `StartH`; `StartM` has the metadata half).
* **`RunS j`**: the support invariant of `wRunC` at clock `j` (before the pass): `SInv`, (X2), (F-a), W12,
  `TabCoh`. Origins, (P2), (P3), the partition and the register clock come from GF's `RunM`.
* **`SplitDiagC j`**: the corrected split of every ordinary record of clock `j` is diagonal in the working
  frame (`I1WTSupp.primOK_T`'s `hd`; `DT.gd_diag_of_diagAll` at clock `j`).

Statements (frozen, proved):

* `runS_wRunC`: `RunS` at every clock `≤ N` under `AdmC`, `Sched`, `Valid`, `StartM`, `StartS` and
  `SplitDiagC` at the clocks `< N`.
* **`suppC_wRunC`**: `SuppC` at every clock `≤ N`, same hypotheses with `SplitDiagC` at the clocks `≤ N`
  (the proof reads `SplitDiagC` at the clocks `≤ j` at clock `j`: the pass of clock `j` is shown
  `PrimOK`, whose `gd_diag` is `SplitDiagC j`; `≤ N` matches `DTRun.diagAll_uptoC`).
* **`startS_fstartY`**: the canonical start at the rule's mask satisfies `StartS` under `HypY` (as T1's
  `startM_fstartY`): `SInv` from the rule's `WellFormed` (`I1MRun.sinv_of_wf`), W12 from (J0), gates
  one, no table.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.GF

open MBL ImbrieModel PX.PW PX.RS PX.FC

variable {L : ℕ}

/-- **The support start**: T7's support invariant, (F-a), W12, no table. -/
structure StartS (Y0 : GState L) : Prop where
  s : I1MPass.SInv Y0.st
  FA : I1VFrame.FA Y0.st
  herm : I1WHerm.HermSt Y0.st
  notab : ∀ j, ¬ (Y0.st.atom j).IsTable

section Run
variable (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **The support invariant of `wRunC` at clock `j`** (before the pass). -/
structure RunS (j : ℕ) : Prop where
  s : I1MPass.SInv (wRunC par W D ω o Y0 F0 H j).Y.st
  x2 : I1MStep.X2 (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F
  FA : I1VFrame.FA (wRunC par W D ω o Y0 F0 H j).Y.st
  herm : I1WHerm.HermSt (wRunC par W D ω o Y0 F0 H j).Y.st
  tab : I1TCover.TabCoh (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F

/-- **DT's input at clock `j`**: the corrected split of every ordinary record is diagonal. -/
def SplitDiagC (j : ℕ) : Prop :=
  ∀ i, (I1WTRun.splitT par (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F
    (wRunC par W D ω o Y0 F0 H j).gt ((wRunC par W D ω o Y0 F0 H j).Y.st.ord.entry i).op).IsDiag

variable {par W D ω o Y0 F0 H}

/-- **SP2, the invariant.** -/
theorem runS_wRunC (hA : AdmC par W D ω o Y0 F0 H) (hS : Sched W.P W.par) (hP : W.P.Valid)
    (hs : StartM W.P Y0 F0) (h0 : StartS Y0) (N : ℕ)
    (hD : ∀ j < N, SplitDiagC par W D ω o Y0 F0 H j) :
    ∀ j ≤ N, RunS par W D ω o Y0 F0 H j := fun j hj =>
  have h := SP2.runSC_upto hA hS hP hs h0.s h0.FA h0.herm h0.notab N hD j hj
  ⟨h.s, h.x2, h.FA, h.herm, h.tab⟩

/-- **SP2, the headline**: the support clauses of `OpH` at every clock `≤ N` of `wRunC`. -/
theorem suppC_wRunC (hA : AdmC par W D ω o Y0 F0 H) (hS : Sched W.P W.par) (hP : W.P.Valid)
    (hs : StartM W.P Y0 F0) (h0 : StartS Y0) (N : ℕ)
    (hD : ∀ j ≤ N, SplitDiagC par W D ω o Y0 F0 H j) :
    ∀ j ≤ N, SuppC (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (wRunC par W D ω o Y0 F0 H j).F :=
  SP2.suppC_upto hA hS hP hs h0.s h0.FA h0.herm h0.notab N hD

end Run

/-- **SP2, the start**: the canonical start at the rule's mask satisfies `StartS`, under `HypY`. -/
theorem startS_fstartY {P : Params} {par : PP.RegParams} {n : Birth.Stage.Numerics} {C : ℝ}
    {ω : Disorder} (h : HypY P par n C ω) (o : ℤ) (L : ℕ) (plus : Config L) :
    StartS (fstartY P n (SB.mask n ω) ω o L plus) := by
  have hW := (startY_inv_of h o L plus).inv.wf
  have he := strip_startY P n ω o L par plus
  refine ⟨?_, I1VAlong.FA_of_gates_one _ fun _ => rfl, ?_, ?_⟩
  · rw [← he]
    exact I1MRun.sinv_of_wf hW
  · rw [← he]
    exact I1WHerm.hermSt_of_j0 hW.j0
  · rintro (b | i) ⟨K, ρ, hk⟩ <;> cases hk

end PX.GF
