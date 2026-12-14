import imbrie.DTL1
import imbrie.I1TCover

/-! # DTListThm · item L1 (DT round): the list lemma

The frozen statement of `DTList.tmapL_diag`, verbatim, moved here by the coordinator
because its proof (`DTL1.tmapL_diag_L1`) imports `DTList`. -/

open scoped Classical

namespace PX.DT

open MBL I1TCover

variable {L : ℕ}

/-- **Item L1 (the list lemma (3), diagonal form).** Under DT1 for `V` and `cl`, the split carried to
the frame is diagonal, for every operator. -/
theorem tmapL_diag {par : I1FRun.Params} {V : Op L} {cl : List (I1FRun.Core L)} {e : ℕ → Config L → ℝ}
    (h : FrameRes V cl e) (M : Op L) :
    (V * TmapL par cl (star V * M * V) * star V).IsDiag := by
  exact tmapL_diag_L1 h M

end PX.DT
