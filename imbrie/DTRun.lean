import imbrie.DTR2Run

/-!
# DTRun · DT1 carried along the completed run `wRunC` and DT2 along `wRunC` (DT round)

Design: `DT_design.md` §§3, 5, 6. Work order: `DT_workorder.md` item R2.

**The hypothesis set of DT2** (judge's correction (a): `OpH` at **every** clock):

* `hH : I1Geom.Adm W.par H`, `hs : StartH Y0 F0` (the hypotheses of `I1WTAdm.inv_uptoT`);
* `h0 : I1VFrame.FBf Y0.st (cc F0)` ((F-b) at the start, as in `wRunT_FBf`, `wRunC_eq_one'`);
* `hϑ : par.ϑ = W.ϑ` (so that `W.ϑ` vanishes on `[1/2, ∞)`, `I1FRun.Params.ϑ_zero`), `hε : 0 ≤ W.P.ε`;
* `hO : ∀ j < N, OpH W (pass of clock j) (register of clock j) (birthsAt H j)`.

No `DiagT`, no `ClockOK*`, no cover. The conclusion is DT2 (`DiagAll`) at every clock `≤ N`: at clock
`j` it uses `OpH` at the clocks `< j` only. The induction is simultaneous: `DTInvC j` gives
`FrameRes` (F1), hence `DiagAll j` (F2), hence `DiagT j`, hence (F-c) after the pass and `BirthSep`,
hence `StepW` at clock `j`, hence `DTInvC (j+1)`.

`TabLoc` is carried (S3 (a)); it is empty at the start. (It could also be read off `OpH.suppT` at the
pass of the same clock, since the completed pass changes neither the frame nor a table, but not at the
last clock `N`, where there is no `OpH`.)

Frozen, all proved (`DTR2Port`/`DTR2Run`): `DTInvC`, `dtInv_zeroC`, `dtInv_succC`, `diagAll_uptoC` (R2).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.DT

open ImbrieModel PX.PW PX.RS PX.FC

variable {L : ℕ}

/-! ## R2 · along `wRunC` -/

section RunC
variable (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **The DT invariant along `wRunC`** (the fields of `I1WTAdm.InvT`, at `wRunC`, and the DT fields). -/
structure DTInvC (j : ℕ) : Prop where
  FA : I1VFrame.FA (wRunC par W D ω o Y0 F0 H j).Y.st
  FC : I1VFrame.FC (wRunC par W D ω o Y0 F0 H j).Y.st
  tab : I1TCover.TabCoh (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F
  part : I1TAdm.PartOK (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F
  stored : I1TAdm.StoredOK (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F
  frame : I1H5Frame.FrameInv (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F
  ord : RegOrd (wRunC par W D ω o Y0 F0 H j).F
  tabLoc : TabLoc (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F
  gap : GapInv (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F
    (wRunC par W D ω o Y0 F0 H j).gt

variable {par W D ω o Y0 F0 H}

/-- **Item R2 (a).** -/
theorem dtInv_zeroC (hs : I1TAdmRun.StartH Y0 F0) : DTInvC par W D ω o Y0 F0 H 0 :=
  let h : DTInvC' par W D ω o Y0 F0 H 0 := dtInv_zeroC' hs
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩

/-- **Item R2 (b).** One clock of `wRunC`. -/
theorem dtInv_succC (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε) (hH : I1Geom.Adm W.par H)
    (hs : I1TAdmRun.StartH Y0 F0) (h0 : I1VFrame.FBf Y0.st (I1OpStep.cc F0)) {j : ℕ}
    (hI : DTInvC par W D ω o Y0 F0 H j)
    (hO : I1TAdmOp.OpH W (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (wRunC par W D ω o Y0 F0 H j).F
      (I1OpRun.birthsAt H j)) :
    DiagAll par (wRunC par W D ω o Y0 F0 H j) ∧ DTInvC par W D ω o Y0 F0 H (j + 1) :=
  let h := dtInv_succC' hϑ hε hH hs h0 ⟨hI.1, hI.2, hI.3, hI.4, hI.5, hI.6, hI.7, hI.8, hI.9⟩ hO
  ⟨h.1, h.2.1, h.2.2, h.2.3, h.2.4, h.2.5, h.2.6, h.2.7, h.2.8, h.2.9⟩

/-- **Item R2 (c). DT2 along `wRunC`**, every clock `≤ N`, under `OpH` at every clock `< N`. -/
theorem diagAll_uptoC (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε) (hH : I1Geom.Adm W.par H)
    (hs : I1TAdmRun.StartH Y0 F0) (h0 : I1VFrame.FBf Y0.st (I1OpStep.cc F0)) (N : ℕ)
    (hO : ∀ j < N, I1TAdmOp.OpH W (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (wRunC par W D ω o Y0 F0 H j).F
      (I1OpRun.birthsAt H j)) :
    ∀ j ≤ N, DiagAll par (wRunC par W D ω o Y0 F0 H j) :=
  diagAll_uptoC' hϑ hε hH hs h0 N hO

end RunC

end PX.DT
