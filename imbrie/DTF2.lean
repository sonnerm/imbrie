import imbrie.DTF1
import imbrie.DTListThm
import imbrie.I1TCover
import imbrie.I1WTRun
import imbrie.I1H5Frame

/-!
# DTF2 · item F2 of the DT round (`diagAll_of`)

Statement copies for `DTDefs` (which imports this file), stated with the `PX.DT.F1` copies of the root
definitions (`RegOrd`, `TabLoc`, `GapInv`; definitionally the root's). Log: `DT_F2_log.md`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.DT.F2

open MBL PX I1TCover I1WTRun I1H5Frame

variable {L : ℕ}

theorem diag_of {X : State L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ} (par : I1FRun.Params)
    (hfi : FrameInv X F) (hR : RegDisj F) (hO : F1.RegOrd F) (hB : I1VFrame.FBf X F)
    (hC : I1VFrame.FC X) (hH : I1WHerm.HermSt X) (hTL : F1.TabLoc X F) (hG : F1.GapInv X F gt)
    (M : Op L) : (splitT par X F gt M).IsDiag := by
  have h := F1.frameRes_of' hfi hR hO hB hC hH hTL hG
  exact tmapL_diag (par := par) h M
