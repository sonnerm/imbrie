import imbrie.QPBXWO
import imbrie.QLShell

/-! # QPBXKer · package KER-row of the BX ladder -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QPBXKer

theorem hGapRow : QPBXW.GapRowStmt := by
  intro L X B hs l r u v
  have hsv : ∀ (j : X.aIdx) (w : Config L),
      QLShell.sv X j (QLWin.winS X.part B l r) w =
        ((X.atom j).op (MBL.splice (QLWin.winS X.part B l r) w X.plus)
          (MBL.splice (QLWin.winS X.part B l r) w X.plus)).re := by
    intro j w
    unfold QLShell.sv QLShell.zc
    congr 1
    apply ImbrieModel.CrowdedRun.diagonal_reads (hs j)
    intro s hsm
    simp [MBL.splice, hsm]
  have hE : ∀ w : Config L, Weak.eref X (MBL.splice (QLWin.winS X.part B l r) w X.plus) =
      ∑ j, QLShell.sv X j (QLWin.winS X.part B l r) w := by
    intro w
    unfold Weak.eref State.D
    simp only [Matrix.sum_apply, Complex.re_sum, hsv]
  unfold PV.Frame.gap
  simp only [QLShell.Δ_site, Finset.sum_sub_distrib, hE]

end QPBXKer
