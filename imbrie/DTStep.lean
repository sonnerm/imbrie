import imbrie.DTS1
import imbrie.DTS3

/-!
# DTStep · one clock: the register order and the gap/table-locality step lemmas (DT round)

Design: `DT_design.md` §4. Work order: `DT_workorder.md` items S1, S3.

**`StepW W c Z F bs`** is the part of `I1TStep.StepH` that the step lemmas actually use
(`judge_dt_diag.md`: FA, (BL), (A0), the coarsening, (X2), (F-c), the supports, (G2)
and (K3)); it adds (BS) (`BirthSep`) and keeps `cellS` (added by the coordinator,
`DT_workorder.md` amendment, since S3 needs it), dropping `herm`, `A2`, `pendLoc`, `pendFin`, `gpos`,
`ctx` and the cover `CovD`, which is not available along `wRunC` before DT2 is known.

Frozen, all proved (`DTS1`, `DTS3`):

* **S1** `regOrd_commitBs`: `RegOrd` is kept by the commits of a clock under `ClockH` (survivors are
  filtered from the register; a survivor whose guard meets a new `B` is absorbed by (G2) and removed by
  `commitOne`; two births of one clock have disjoint guards (G1); new cores are appended).
* **S3** `tabLoc_step`, `gapInv_step`: `TabLoc` and `GapInv` after the step. `gapInv_step` reads the gate
  of a new core: `χ ≠ 0` forces `gSum < 1/2` (`I1FRun.Params.ϑ_zero` via `par.ϑ = W.ϑ`), hence `gSum < 1`,
  hence every eigenvalue gap of every slice is `> g` (`I1Gate.one_le_gateSum`), and `g ≠ 0` (with
  `0 ≤ ε`, `g = 0` would give `gSum ≥ 1` because `B` is nonempty); the working table of the new core is
  `Ftab = Tall · sRot A sRot^* · Tall^*` = `sRot A sRot^*` on the core's sites (`Ftab_isDiag`), whose
  diagonal entry at `z` is the `z|_B`-th eigenvalue of the slice of `A` at the context `z|_{S∖B}`.
  A surviving table is unchanged in the working frame (`I1VCompose.commute_Tall`), and so is its gate
  (`setGates` touches only the new `B`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.DT

open ImbrieModel PX.PW PX.RS

variable {L : ℕ}

/-- **The step hypotheses the table lemmas use** (no cover, no gate positivity, no context split). -/
structure StepW (W : I1WRun.WPar) (c : PP.StepCfg) (Z : GState L) (F : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) : Prop extends I1TStep.ClockH F bs where
  tab : I1TCover.TabCoh Z.st F
  FA : I1VFrame.FA Z.st
  FC : I1VFrame.FC Z.st
  loc : I1VFrame.BirthLoc W.P Z (I1OpStep.cc (I1OpStep.commitBs c F bs)) bs
  sep : I1VFrame.BirthSep W.P Z (I1OpStep.cc (I1OpStep.commitBs c F bs)) bs
  coarsen : I1VCompose.Coarsen Z (I1OpStep.cc (I1OpStep.commitBs c F bs))
  suppA : ∀ j, ¬ (Z.st.atom j).IsTable →
    MFI.SupportedOn (Z.st.part.phys (Z.st.atom j).book) (Z.st.atom j).op
  suppT : ∀ j K ρ, (Z.st.atom j).kind = .table K ρ → ∀ Pc ∈ F.cores, clip L Pc.iv = K →
    MFI.SupportedOn (clip L Pc.guard) (Z.st.atom j).op
  /-- the new cell of a birth is its guard (added by the coordinator after S3, `DT_S23_log.md`:
  without it a stored cell meeting `S` outside it widens the new cell; along the run it comes from
  `I1TAdm.cellS_of` as `coarsen` from `coarsen_of`) -/
  cellS : ∀ τ : I1OpStep.TIx L bs,
    (I1OpStep.sPart L (I1OpStep.cc (I1OpStep.commitBs c F bs))).cell
      (I1OpStep.sCell (I1OpStep.cc (I1OpStep.commitBs c F bs)) bs τ) =
    clip L (I1VCompose.tS τ)

/-! ## S1 · the order of the register -/

/-- **Item S1.** The commits of a clock keep the order of the register. -/
theorem regOrd_commitBs {c : PP.StepCfg} {F : PP.Reg} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    (hC : I1TStep.ClockH F bs) (hO : RegOrd F) : RegOrd (I1OpStep.commitBs c F bs) :=
  regOrd_commitBs_aux hC hO

/-! ## S3 · `TabLoc` and `GapInv` after the step -/

section Tables
variable {W : I1WRun.WPar} (D : Diag L) {ω : Disorder} {o : ℤ} {c : PP.StepCfg} {Z : GState L}
  {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ} {bs : List (PP.Iv × PP.Iv × PP.Iv)}

/-- **Item S3 (a).** The working tables after the step act on their guards: a survivor's table is
unchanged; a new table is `Ftab`, which acts on the new guard (`I1VFrame.BirthLoc`, `Coarsen`). -/
theorem tabLoc_step (hH : StepW W c Z F bs) (hTL : TabLoc Z.st F) :
    TabLoc (I1TStep.gS W D c Z F bs).out.st (I1OpStep.cc (I1OpStep.commitBs c F bs)) :=
  tabLoc_step_aux D hH.toClockH hH.loc hH.sep hH.cellS hTL

/-- **Item S3 (b).** The gap clause after the step. -/
theorem gapInv_step (par : I1FRun.Params) (hϑ : par.ϑ = W.ϑ) (_hε : 0 ≤ W.P.ε)
    (hH : StepW W c Z F bs) (hG : GapInv Z.st F gt) :
    GapInv (I1TStep.gS W D c Z F bs).out.st (I1OpStep.cc (I1OpStep.commitBs c F bs))
      (I1WRun.setGates W ω o Z gt bs) :=
  gapInv_step_aux D par hϑ hH.toClockH hH.loc hH.sep hH.cellS hG

end Tables

end PX.DT
