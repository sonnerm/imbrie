import imbrie.DTR2Port
import imbrie.DTStep

/-!
# DTR2Run · item R2: DT1 carried along `wRunC`, DT2 at every clock (DT round)

Work order: `DT_workorder.md` item R2. Log: `DT_R2_log.md`.

`DTRun.DTInvC` lives in the root file `DTRun`, which would import this file; so the invariant is restated
here as `DTInvC'` (the same nine fields, same order), and the root's one-line proofs convert between
the two by the anonymous constructor. `dtInv_zeroC'`, `dtInv_succC'`, `diagAll_uptoC'` are the root
statements of `dtInv_zeroC`, `dtInv_succC`, `diagAll_uptoC` with `DTInvC'` for `DTInvC`.

Route (as `DT_design.md` §3, along `wRunC`): `DTInvC' j` gives DT2 at `j` by F2 (`diagAll_of`; `RegDisj`
from `I1Geom.cores_disjoint`, (F-b) from `wRunC_FBf`, W12 from `w12_wRunC'`), hence (F-c) after the pass
(`FC_wPassC`), (BL), (BS) (`locSepC`), hence `StepW` at clock `j` (`cellS` from `I1TAdm.cellS_of`,
`coarsen` from `coarsen_of`, `suppA`, `suppT` from `OpH`), hence `DTInvC' (j+1)` by `inv_succC`,
`frameInv_step_of`, S1, S3.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.DT

open ImbrieModel PX.PW PX.RS PX.FC

variable {L : ℕ}

section RunC
variable (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- `DTRun.DTInvC`, restated (the root file imports this one). -/
structure DTInvC' (j : ℕ) : Prop where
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

/-- **R2 (a)** (statement of `dtInv_zeroC`). -/
theorem dtInv_zeroC' (hs : I1TAdmRun.StartH Y0 F0) : DTInvC' par W D ω o Y0 F0 H 0 := by
  have hI := inv_zeroC (par := par) (W := W) (D := D) (ω := ω) (o := o) (H := H) hs
  have hc : (wRunC par W D ω o Y0 F0 H 0).F.cores = [] := by
    show (I1OpStep.cc F0).cores = []
    rw [hs.reg]
    rfl
  have hr : I1TCover.regIn (L := L) (wRunC par W D ω o Y0 F0 H 0).F = [] := by
    unfold I1TCover.regIn
    rw [hc]
    rfl
  refine ⟨hI.FA, hI.FC, hI.tab, hI.part, hI.stored,
    I1H5Frame.frameInv_single Y0.st (I1OpStep.cc F0) hs.FA hs.single, ?_, ?_, ?_⟩
  · unfold RegOrd
    rw [hc]
    exact List.Pairwise.nil
  · intro Pc hPc
    rw [hr] at hPc
    exact absurd hPc (List.not_mem_nil)
  · intro Pc hPc
    rw [hr] at hPc
    exact absurd hPc (List.not_mem_nil)

/-- DT2 at a clock of `wRunC` from the DT invariant there (no `OpH` needed at that clock). -/
theorem diagAll_of_invC (hH : I1Geom.Adm W.par H) (hs : I1TAdmRun.StartH Y0 F0)
    (h0 : I1VFrame.FBf Y0.st (I1OpStep.cc F0)) {j : ℕ} (hI : DTInvC' par W D ω o Y0 F0 H j) :
    DiagAll par (wRunC par W D ω o Y0 F0 H j) :=
  diagAll_of par hI.frame (regDisj_C hH hs j) hI.ord (wRunC_FBf par W D ω o Y0 F0 H h0 j) hI.FC
    (w12_wRunC' par W D ω o Y0 F0 H hs.herm j) hI.tabLoc hI.gap

/-- **R2 (b)** (statement of `dtInv_succC`). -/
theorem dtInv_succC' (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε) (hH : I1Geom.Adm W.par H)
    (hs : I1TAdmRun.StartH Y0 F0) (h0 : I1VFrame.FBf Y0.st (I1OpStep.cc F0)) {j : ℕ}
    (hI : DTInvC' par W D ω o Y0 F0 H j)
    (hO : I1TAdmOp.OpH W (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (wRunC par W D ω o Y0 F0 H j).F
      (I1OpRun.birthsAt H j)) :
    DiagAll par (wRunC par W D ω o Y0 F0 H j) ∧ DTInvC' par W D ω o Y0 F0 H (j + 1) := by
  have hd := diagAll_of_invC hH hs h0 hI
  have hIC : InvC par W D ω o Y0 F0 H j := ⟨hI.FA, hI.FC, hI.tab, hI.part, hI.stored⟩
  have hR := clockH_jC (par := par) (D := D) (ω := ω) (o := o) hH hs j
  obtain ⟨hloc, hsep⟩ := locSepC hH hs hIC hO hd
  have hTZ := tabCoh_cpassC W.P (I1WTRun.compPrimT par W.P (wRunC par W D ω o Y0 F0 H j).F
    (wRunC par W D ω o Y0 F0 H j).gt (wRunC par W D ω o Y0 F0 H j).Y.st)
    (I1JPass.IsLongF W.P (wRunC par W D ω o Y0 F0 H j).Y.st) hI.tab
  have hd' := cells_nextC (par := par) (D := D) (ω := ω) (o := o) hH hs j
  have hW : StepW W (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k)
      (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (wRunC par W D ω o Y0 F0 H j).F
      (I1OpRun.birthsAt H j) :=
    ⟨hR, hTZ, hI.FA, FC_wPassC par W _ hI.FC hd, hloc, hsep, I1TAdm.coarsen_of hI.part hd', hO.suppA,
      hO.suppT, I1TAdm.cellS_of hR hd'⟩
  have hI' := inv_succC hH hs hIC hO hd
  refine ⟨hd, hI'.FA, hI'.FC, hI'.tab, hI'.part, hI'.stored, ?_, ?_, ?_, ?_⟩
  · exact I1H5Frame.frameInv_step_of D hI.frame
      ⟨hR, hI.FA, hloc, I1TAdm.coarsen_of hI.part hd', I1TAdm.cellS_of hR hd'⟩
  · exact regOrd_commitBs hR hI.ord
  · exact tabLoc_step D hW (tabLoc_cpassC W.P _ _ _ hI.tabLoc)
  · exact gapInv_step D par hϑ hε hW (gapInv_cpassC W.P _ _ _ hI.gap)

/-- **R2 (c)** (statement of `diagAll_uptoC`): DT2 along `wRunC` at every clock `≤ N`, under `OpH` at
every clock `< N`. -/
theorem diagAll_uptoC' (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε) (hH : I1Geom.Adm W.par H)
    (hs : I1TAdmRun.StartH Y0 F0) (h0 : I1VFrame.FBf Y0.st (I1OpStep.cc F0)) (N : ℕ)
    (hO : ∀ j < N, I1TAdmOp.OpH W (wPassC par W (wRunC par W D ω o Y0 F0 H j))
      (wRunC par W D ω o Y0 F0 H j).F (I1OpRun.birthsAt H j)) :
    ∀ j ≤ N, DiagAll par (wRunC par W D ω o Y0 F0 H j) := by
  have key : ∀ j ≤ N, DTInvC' par W D ω o Y0 F0 H j := by
    intro j
    induction j with
    | zero => exact fun _ => dtInv_zeroC' hs
    | succ j ih =>
      exact fun hj => (dtInv_succC' hϑ hε hH hs h0 (ih (by omega)) (hO j (by omega))).2
  exact fun j hj => diagAll_of_invC hH hs h0 (key j hj)

end RunC

end PX.DT
