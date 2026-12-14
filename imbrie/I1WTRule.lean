import imbrie.I1WTAgree
import imbrie.I1MRuleCore
import imbrie.I1MRuleCtl
import imbrie.I1TCover
import imbrie.I1WTRun
import imbrie.I1MRule
import imbrie.SJWitness

/-!
# I1WTRule: the corrected run along the rule's own history — worker T8, stage W-2 (Theorem A)

Sources: T7's objects and theorems at the rule's own history (`I1MRule.rX`, `rH`, `rW`, `rY0`, `rRun`,
`split_rule`; `I1MRuleCtl.ctlAt_rule`: T6's `CtlOK` derived; `I1MRuleCore.coreAt_rule`: T6's `CoreOK`
derived, every gate one), T1's `I1WAgree.wRun_rule`, T8's `I1WTAgree.wRunT_eq_upto`. Log:
`imbrie/I1WT_log.md` §3.

* **`split_ruleT`**: T5's split agreement at every clock `≤ N` of `𝔚` along the rule's own history, with
  NO hypothesis beyond those of `wRun_rule` (T7's `split_rule` with `ctlAt_rule`, `coreAt_rule`).
* **`wRunT_rule_eq`**: along the rule's own history the corrected run IS T1's run at every clock `≤ N`.
* **`wRunT_rule'`** (Theorem A for the corrected run, tier 3): the rule's actual run from the prefix,
  stripped, is the corrected run at its own history, every gate one — under the hypotheses of
  `wRun_rule` only (no `GateOneOK` input: compare `I1WTAgree.wRunT_rule`).
* `covT_ruleT` (the cover, (H5) at the births of the clocks `< N` the only per-clock input);
* **`w12_ruleH5T`, `w11c_ruleH5T`**: W12 and W11 (c) for the corrected run `wRunPT` at the rule's own
  history, clocks `≤ N`, under the hypotheses of `wRun_rule`, `par'.ϑ = ϑ` and (H5).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1WTRule

open MBL ImbrieModel PX PX.RS PX.RP I1TCover I1WTRun I1MRule
open Birth.Stage (Numerics)

variable {L : ℕ}

section Rule
variable (bp : BoxPar) {P : PX.Params} {par : PP.RegParams} {n : Numerics} {C : ℝ} {ω : Disorder}
  {o : ℤ} (plus : Config L) (D : Diag L) (θ0 : ℝ) (K : Count.Consts) (h : SB.Hyp P par n C ω)
  (hSm : P.Small θ0) (hK : P.Compat K) (N : ℕ) (ϑ : ℝ → ℝ) (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1)
  (hτ : 0 < bp.τ0) (hε : 0 < P.ε) (par' : I1FRun.Params)
include h hSm hK hϑ hτ hε

/-- **T5's split agreement along the rule's own history, at every clock `≤ N`, with no hypothesis
beyond those of `wRun_rule`** (T7's `split_rule`, `ctlAt_rule`, `coreAt_rule`). -/
theorem split_ruleT (j : ℕ) (hj : j ≤ N) :
    SplitAgree par' (rRun bp P par n ω o plus D ϑ N j).Y (rRun bp P par n ω o plus D ϑ N j).F
      (rRun bp P par n ω o plus D ϑ N j).gt :=
  split_rule bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par'
    (fun i hi => I1MRuleCtl.ctlAt_rule (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε i hi)
    (fun i hi => I1MRuleCore.coreAt_rule (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε i hi) j hj

/-- **Along the rule's own history the corrected run is T1's run**, at every clock `≤ N`. -/
theorem wRunT_rule_eq (j : ℕ) (hj : j ≤ N) :
    wRunPT par' (rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus (rH bp P par n ω o plus D N) j =
      rRun bp P par n ω o plus D ϑ N j :=
  I1WTAgree.wRunT_eq_upto par' (rW bp P par ω o ϑ) D ω o (rY0 bp P n ω o plus) I1Geom.reg0
    (rH bp P par n ω o plus D N) N
    (fun i hi => split_ruleT bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' i hi.le) j hj

/-- **Theorem A for the corrected run** (tier 3), under the hypotheses of `I1WAgree.wRun_rule` only:
at every step `j ≤ N` the rule's actual run from the prefix, stripped, is the corrected run from the
prefix at the rule's mask along the run's own history, and every current core has `χ_B = 1`. -/
theorem wRunT_rule' (j : ℕ) (hj : j ≤ N) :
    I1OpStep.stripPair (rX bp P par n ω o plus D j) =
        ((wRunPT par' (rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus (rH bp P par n ω o plus D N) j).Y,
          (wRunPT par' (rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus (rH bp P par n ω o plus D N) j).F) ∧
      I1WAgree.AllOneSt (wRunPT par' (rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus (rH bp P par n ω o plus D N) j) := by
  rw [wRunT_rule_eq bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' j hj]
  exact I1WAgree.wRun_rule (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj

/-- **The cover of the corrected run along the rule's own history**, clocks `≤ N`: the only per-clock
input is T4's frame split (H5) at the births of the clocks `< N` (T7's `cov_rule` transported). -/
theorem covT_ruleT (hϑ' : par'.ϑ = ϑ)
    (hctx : ∀ j < N, ∀ τ : I1OpStep.TIx L (I1OpRun.birthsAt (rH bp P par n ω o plus D N) j),
      I1UGate.CtxSplit ((I1WRun.wPass (rW bp P par ω o ϑ) (rRun bp P par n ω o plus D ϑ N j)).st.S : Op L)
        (clip L (I1OpStep.tB τ)) (clip L (I1VCompose.tS τ))) (j : ℕ) (hj : j ≤ N) :
    CovT par' (wRunPT par' (rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus (rH bp P par n ω o plus D N) j).Y
        (wRunPT par' (rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus (rH bp P par n ω o plus D N) j).F
        (wRunPT par' (rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus (rH bp P par n ω o plus D N) j).gt ∧
      TabCoh (wRunPT par' (rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus (rH bp P par n ω o plus D N) j).Y.st
        (wRunPT par' (rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus (rH bp P par n ω o plus D N) j).F := by
  rw [wRunT_rule_eq bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' j hj]
  exact cov_rule bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' hϑ'
    (fun i hi => I1MRuleCtl.ctlAt_rule (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε i hi)
    (fun i hi => I1MRuleCore.coreAt_rule (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε i hi) hctx j hj

section H5
variable (hϑ' : par'.ϑ = ϑ)
  (hctx : ∀ j < N, ∀ τ : I1OpStep.TIx L (I1OpRun.birthsAt (rH bp P par n ω o plus D N) j),
    I1UGate.CtxSplit ((I1WRun.wPass (rW bp P par ω o ϑ) (rRun bp P par n ω o plus D ϑ N j)).st.S : Op L)
      (clip L (I1OpStep.tB τ)) (clip L (I1VCompose.tS τ)))
include hϑ' hctx

/-- **W12 for the corrected run along the rule's own history**, clocks `≤ N` (T7's `w12_ruleH5`). -/
theorem w12_ruleH5T (j : ℕ) (hj : j ≤ N) :
    let x := wRunPT par' (rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus (rH bp P par n ω o plus D N) j
    (∀ i, (I1OpPhys.phys x.Y.st (x.Y.st.ord.entry i).op).IsHermitian) ∧
      (∀ q, (I1OpPhys.phys x.Y.st (x.Y.st.pend.entry q).op).IsHermitian) ∧
      (∀ k, (I1OpPhys.phys x.Y.st (x.Y.st.atom k).op).IsHermitian) := by
  intro x
  have hc := covT_ruleT bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' hϑ' hctx j hj
  exact I1TRun.w12_of_cov hc.1 hc.2

/-- **W11 (c) for the corrected run along the rule's own history** (T7's `w11c_ruleH5`). -/
theorem w11c_ruleH5T (j : ℕ) (hj : j ≤ N) {Pc : PP.Core}
    (hPc : Pc ∈ regIn (L := L) (wRunPT par' (rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus
      (rH bp P par n ω o plus D N) j).F) :
    let x := wRunPT par' (rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus (rH bp P par n ω o plus D N) j
    (tabSum x.Y.st (clip L Pc.iv)).IsHermitian ∧ I1FTens.Loc (clip L Pc.guard) (tabSum x.Y.st (clip L Pc.iv)) ∧
      (∀ i : Fin L, (∀ Pc' ∈ x.F.cores, i ∉ clip L Pc'.iv) →
        Commute (tabSum x.Y.st (clip L Pc.iv)) (I1FTens.Zs i)) ∧
      (∀ Pc' ∈ regIn (L := L) x.F, clip L Pc'.iv ⊆ clip L Pc.guard \ clip L Pc.iv →
        Commute (tabSum x.Y.st (clip L Pc.iv)) (tabSum x.Y.st (clip L Pc'.iv)) ∧
        ((x.gt Pc'.iv).1 = 0 → I1FTens.Loc (clip L Pc'.iv)ᶜ (tabSum x.Y.st (clip L Pc.iv)))) ∧
      (∃ bf : I1FRun.BlockForm (clip L Pc.iv) (clip L Pc.guard \ clip L Pc.iv) (tabSum x.Y.st (clip L Pc.iv)),
        (∀ y, I1TRun.BicommW x.Y x.F x.gt (clip L Pc.guard \ clip L Pc.iv) (bf.E y)) ∧
        ((x.gt Pc.iv).1 ≠ 0 → ∀ y a a', a ≠ a' → (x.gt Pc.iv).2 < |bf.lam y a - bf.lam y a'|)) ∧
      (∀ bf : I1FRun.BlockForm (clip L Pc.iv) (clip L Pc.guard \ clip L Pc.iv) (tabSum x.Y.st (clip L Pc.iv)),
        (x.gt Pc.iv).1 = par'.ϑ (I1Gate.gateSum (I1FRun.pGate (clip L Pc.iv) (clip L Pc.guard \ clip L Pc.iv))
          (x.gt Pc.iv).2 bf.lam)) := by
  intro x
  have hc := covT_ruleT bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' hϑ' hctx j hj
  exact I1TRun.w11c_of_cov hc.1 hPc

end H5

end Rule

/-- **Non-vacuity of `wRunT_rule'`**: its hypotheses hold together at the legal parameters `PJ` of `SJ`
on the witness sample `ω1` (T1's example for `wRun_rule`), with any box constants with `τ_0 > 0`. -/
example (bp : BoxPar) (hτ : 0 < bp.τ0) (plus : Config 1) (D : Diag 1) (N : ℕ) :=
  wRunT_rule' bp (o := 0) plus D PX.RunInst.θ0 PX.RunInst.K0
    (PX.SJ.legal_params PX.SJ.ω1 PX.SJ.ω1_unit).1 (PX.SJ.legal_params PX.SJ.ω1 PX.SJ.ω1_unit).2.2.1
    (PX.SJ.legal_params PX.SJ.ω1 PX.SJ.ω1_unit).2.2.2.1 N I1FInst.theta0 I1FInst.par0.ϑ_one hτ
    PX.SJ.εJ_pos I1FInst.par0

end I1WTRule
