import imbrie.I1KSplitT
import imbrie.I1KStartT
import imbrie.I1TCover
import imbrie.I1VAlong
import imbrie.I1WRun

/-!
# I1KRun: T6's two inputs of T5's assembly `I1TRun.RunOK`, in T5's exact form (tasks K-1, K-2, K-3)

Worker T6, round I1c; log `imbrie/I1K_log.md` §5. T5's `I1TRun.RunOK par W D ω o Y0 F0 H` (W11 (a)–(c),
W9, W12 for `𝔚`) takes (i) the start `CovT` and `TabCoh` at clock `0`, (ii) at every clock
`ClockOK.split = SplitAgree …` (`I1T_log.md` §6.1).

* **`start_prefix`**: (i) for `𝔚` from the prefix (`Y0 = fstart …`, `F0 = reg0`), ANY parameters.
* **`splitAgree_clock`**: (ii) at a clock of `wRun` from (F-b) at the start, `RegDisj` at that clock
  (itself a field of `ClockOK`; `disj_of_regDisj`), `CtlOK` and `CoreOK` at that clock.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1KRun

open MBL ImbrieModel PX.PW PX.RS I1TCover I1WRun
open Birth.Stage (Numerics)

variable {L : ℕ}

/-- **(G1) as T5 states it (`RegDisj`) gives the disjointness of the cores of `𝔚`.** -/
theorem disj_of_regDisj (X : PX.State L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ) (h : RegDisj F) :
    (coreList X F gt).Pairwise fun P Q => Disjoint P.B Q.B := by
  unfold coreList regIn
  rw [List.pairwise_map]
  refine (h.filter _).imp fun {P Q} hPQ => ?_
  show Disjoint (clip L P.iv) (clip L Q.iv)
  rw [Finset.disjoint_left]
  intro i hP hQ
  rw [mem_clip] at hP hQ
  exact hPQ ⟨by omega, by omega⟩

/-- **T6's split input at a clock of `𝔚`** (`ClockOK.split`), from: (F-b) at the free sites at the start
(then along `wRun` by `I1VAlong.wRun_FBf`), (G1) at that clock (`RegDisj`, itself a field of `ClockOK`),
and at that clock `CtlOK` and `CoreOK` for every core of `𝔚`. -/
theorem splitAgree_clock (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ)
    (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) (j : ℕ) (h0 : I1VFrame.FBf Y0.st (I1OpStep.cc F0))
    (hR : RegDisj (wRun W D ω o Y0 F0 H j).F)
    (hctl : I1KSplitAux.CtlOK (Finset.univ.filter fun i => ∀ P ∈ coreList (wRun W D ω o Y0 F0 H j).Y.st
        (wRun W D ω o Y0 F0 H j).F (wRun W D ω o Y0 F0 H j).gt, i ∉ P.B)
      (coreList (wRun W D ω o Y0 F0 H j).Y.st (wRun W D ω o Y0 F0 H j).F (wRun W D ω o Y0 F0 H j).gt))
    (hok : ∀ P ∈ coreList (wRun W D ω o Y0 F0 H j).Y.st (wRun W D ω o Y0 F0 H j).F
      (wRun W D ω o Y0 F0 H j).gt, I1KSplitAux.CoreOK (wRun W D ω o Y0 F0 H j).Y.st.S P) :
    SplitAgree par (wRun W D ω o Y0 F0 H j).Y (wRun W D ω o Y0 F0 H j).F
      (wRun W D ω o Y0 F0 H j).gt :=
  I1KSplitT.splitAgree_of par _ _ _ (disj_of_regDisj _ _ _ hR) (I1VAlong.wRun_FBf W D ω o Y0 F0 H h0 j) hctl hok

/-- **T6's start input in T5's exact form** (`RunOK.start`, `RunOK.tab0`) for `𝔚` from the prefix, at
ANY parameters: `wRunP` is `wRun` from `fstart` with the empty register. -/
theorem start_prefix (par : I1FRun.Params) (W : WPar) (D : Diag L) (n : Numerics) (μ : ℤ → Bool)
    (ω : Disorder) (o : ℤ) (plus : Config L) (H : I1Hist.Hist) :
    CovT par (wRun W D ω o (I1OpStart.fstart W.P n ω o L μ plus) I1Geom.reg0 H 0).Y
      (wRun W D ω o (I1OpStart.fstart W.P n ω o L μ plus) I1Geom.reg0 H 0).F
      (wRun W D ω o (I1OpStart.fstart W.P n ω o L μ plus) I1Geom.reg0 H 0).gt ∧
    TabCoh (wRun W D ω o (I1OpStart.fstart W.P n ω o L μ plus) I1Geom.reg0 H 0).Y.st
      (wRun W D ω o (I1OpStart.fstart W.P n ω o L μ plus) I1Geom.reg0 H 0).F :=
  I1KStartT.start_wRunP par W D n μ ω o plus H

end I1KRun
