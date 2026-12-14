import imbrie.I1KState
import imbrie.I1TCover

/-!
# I1KSplitT: T5's `SplitAgree` from the hypotheses of the split agreement (task K-1, for T5)

Worker T6, round I1c; log `imbrie/I1K_log.md` §2.5. **`splitAgree_of`**: `I1TCover.SplitAgree par Y F gt`
(the input `ClockOK.split` of `I1TRun.covT_wRun`) from: the cores of `𝔚` (T5's `coreList`) pairwise
disjoint, T3's (F-b) at free sites `I1VFrame.FBf` (along `wRun` with no hypothesis, `I1VAlong.wRun_FBf`),
`CtlOK` (IS (G3)), and `CoreOK` for every core with the frame of `Y` (table, gap, factorisation; the
factorisation is necessary: `I1KCE.not_coreOK_C`). This file imports T5's `I1TCover` (built 04:12).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1KSplitT

open MBL PX.PW PX.RS I1KState I1TCover

variable {L : ℕ}

/-- **T5's split agreement from the hypotheses of `I1KSplit.split_agree`** (the input of
`I1TRun.covT_wRun`, field `ClockOK.split`): disjoint cores, T3's (F-b) at free sites (`FBf`), the
controls of every core free or older (`CtlOK`), every core `CoreOK` for the frame of `Y`. -/
theorem splitAgree_of (par : I1FRun.Params) (Y : GState L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ)
    (hdisj : (coreList Y.st F gt).Pairwise fun P Q => Disjoint P.B Q.B)
    (hfree : I1VFrame.FBf Y.st F)
    (hctl : I1KSplitAux.CtlOK (Finset.univ.filter fun i => ∀ P ∈ coreList Y.st F gt, i ∉ P.B)
      (coreList Y.st F gt))
    (hok : ∀ P ∈ coreList Y.st F gt, I1KSplitAux.CoreOK Y.st.S P) : SplitAgree par Y F gt := by
  intro W
  have hcs : (coreList Y.st F gt).map (fun P => (P.B, P.χ)) =
      (I1WPrim.coreUnits F gt : I1WPrim.Units L).filter fun c => decide c.1.Nonempty := by
    unfold coreList
    rw [List.map_map]
    exact units_regIn F gt
  have hfr : ∀ i, (∀ P ∈ coreList Y.st F gt, i ∉ P.B) → Commute (Y.st.S : Op L) (I1FTens.Zs i) := by
    intro i hi
    refine frame_free Y.st F hfree i fun Pc hPc hiP => ?_
    by_cases hne : (clip L Pc.iv).Nonempty
    · exact hi (coreOfReg Y.st gt Pc) (List.mem_map.mpr ⟨Pc, List.mem_filter.mpr
        ⟨hPc, decide_eq_true hne⟩, rfl⟩) hiP
    · exact hne ⟨i, hiP⟩
  exact splitL_agree par (coreList Y.st F gt) Y.st.S (I1WPrim.coreUnits F gt) hcs hdisj hfr hctl hok W

end I1KSplitT
