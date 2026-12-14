import imbrie.FCHyp
import imbrie.FCC3Start
import imbrie.FCRun
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.I1WAgree
import imbrie.I1WTAgree
import imbrie.I1TCover
import imbrie.I1MRule
import imbrie.I1MRuleCtl
import imbrie.I1MRuleCore

/-!
# FCA1Rule · Theorem A for `wRunC` from the canonical start (FC round, item A1)

The rule's run from `startY` (`xA`, its history `hA`), T1's run `wRun` from `fstartY` at the rule's
mask along that history (`runA`). The upstream chain of `I1WTRule.wRunT_rule'` (`I1WAgree.wRun_rule`,
`I1MRule.inv_rX`/`gc_rX`/`ident`, `I1MRuleCtl.nest_rX`/`ctlAt_rule`, `I1MRuleCore.tabCoh_rRun`/
`tabGap_rRun`/`coreAt_rule`, `I1MRule.split_rule`) is restated here at `startY`: every per-state lemma
upstream is generic; only the start facts change (`FC.run_from_startY` for `SJ.rule_run_from_prefix`,
`FC.strip_startY` for `strip_start`, `FC.tabCoh_startY` for `I1KRun.start_prefix`).

Then `wRunC = wRun` up to `N` along the rule's history (`wRunC_eq_runA`): at a state of `wRun` that is
a stripped state of the rule's run with all gates one and the split agreement, the completed pass with
(f3) is `gpassF` at the rule's primitives (`compPrimT_eq`, `compPrim_allOne`, `cpassC_rulePrim`), which
is `gpassZ` where no record is refused (`gpassF_eq_of_noRef`), which is `wPass` (`cpassZ_allOne`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.FC

open MBL ImbrieModel PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun I1WAgree I1TCover
  I1MRule I1MRuleCtl I1MRuleCore
open Birth.Stage (Numerics)

variable {L : ℕ}

section RunA
variable (bp : BoxPar) (P : PX.Params) (par : PP.RegParams) (n : Numerics) (ω : Disorder) (o : ℤ)
  (plus : Config L) (D : Diag L)

/-- The rule's run from the canonical start (= `FC.rXY`). -/
abbrev xA : ℕ → GState L × PP.Reg :=
  runStW (RT.withRq bp P ω o) par D (ruleGate bp (RT.withRq bp P ω o) ω o)
    (I1YDefs.startY (RT.withRq bp P ω o) n ω o L par plus) (SB.startReg (RT.withRq bp P ω o) n ω o L par)

/-- Its history (= `FC.rHY`). -/
abbrev hA (N : ℕ) : I1Hist.Hist :=
  runHist (RT.withRq bp P ω o) par (gpassZ (RT.withRq bp P ω o)) (ruleGate bp (RT.withRq bp P ω o) ω o)
    (xA bp P par n ω o plus D) N

/-- The canonical formal start at the rule's mask. -/
abbrev y0A : GState L := fstartY (RT.withRq bp P ω o) n (SB.mask n ω) ω o L plus

/-- T1's run from the canonical formal start along the rule's history. -/
abbrev runA (ϑ : ℝ → ℝ) (N : ℕ) : ℕ → WSt L :=
  wRun (rW bp P par ω o ϑ) D ω o (y0A bp P n ω o plus) I1Geom.reg0 (hA bp P par n ω o plus D N)

private theorem gc_runStW_zero {P : PX.Params} {par : PP.RegParams} {D : Diag L} {gate : GateRule L}
    {Y0 : GState L} {R0 : PP.Reg} (h : cc R0 = I1Geom.reg0) : GC (runStW P par D gate Y0 R0 0).2 := by
  have h0 : GC (cc R0) := by rw [h]; intro Pc hPc; exact absurd hPc List.not_mem_nil
  exact h0

private theorem nest_runStW_zero {P : PX.Params} {par : PP.RegParams} {D : Diag L} {gate : GateRule L}
    {Y0 : GState L} {R0 : PP.Reg} (h : cc R0 = I1Geom.reg0) : Nest (runStW P par D gate Y0 R0 0).2 := by
  have h0 : Nest (cc R0) := by rw [h]; exact List.Pairwise.nil
  exact h0

private theorem nest_of_cc {R : PP.Reg} (h : Nest (cc R)) : Nest R := h

theorem gc_xA : ∀ j, GC (xA bp P par n ω o plus D j).2
  | 0 => gc_runStW_zero (I1OpStart.cc_startReg (RT.withRq bp P ω o) n ω o L par)
  | j + 1 => gc_strongRegLog _ _ _ (gc_xA j)

/-- The invariants of the rule's run from `startY` (as `I1MRule.inv_rX`). -/
theorem inv_xA (θ0 : ℝ) (K : Count.Consts) {C : ℝ} (h : HypY P par n C ω) (hSm : P.Small θ0)
    (hK : P.Compat K) (j : ℕ) :
    GInv (RT.withRq bp P ω o) ω o (xA bp P par n ω o plus D j).1 ∧
      RInv par (xA bp P par n ω o plus D j).1 (xA bp P par n ω o plus D j).2 ∧
      PP.WFReg par j (xA bp P par n ω o plus D j).2 ∧ Sched (RT.withRq bp P ω o) par ∧
      InterWF (RT.withRq bp P ω o) ω o (gpassZ (RT.withRq bp P ω o) (xA bp P par n ω o plus D j).1).inter ∧
      PendInter (RT.withRq bp P ω o) (gpassZ (RT.withRq bp P ω o) (xA bp P par n ω o plus D j).1) ∧
      GHist (RT.withRq bp P ω o) ω o (gpassZ (RT.withRq bp P ω o) (xA bp P par n ω o plus D j).1).st := by
  obtain ⟨-, hG, hR, hwf, -⟩ := run_from_startY (o := o) plus D (ruleGate bp (RT.withRq bp P ω o) ω o)
    θ0 K (hypY_withRq bp o h) (SJ.withRq_small bp P ω o hSm) (SJ.withRq_compat bp P ω o hK) j
  have h' := SJ.withRq_hyp bp P ω o h.hyp
  have hL := gpassZ_laws (L := L) (RT.withRq bp P ω o) ω o θ0 K h'.valid
    (SJ.withRq_small bp P ω o hSm) (SJ.withRq_compat bp P ω o hK) h.hyp.unit
  exact ⟨hG, hR, hwf, h'.sched, hL.inter _ hG, hL.pend _ hG, hL.hist _ hG⟩

/-- **Agreement from the canonical start**: the rule's run from `startY`, stripped, is the formal run
from `fstartY` at the rule's mask along its own history. -/
theorem agree_xA (θ0 : ℝ) (K : Count.Consts) {C : ℝ} (h : HypY P par n C ω) (hSm : P.Small θ0)
    (hK : P.Compat K) (N : ℕ) :
    ∀ j ≤ N, stripPair (xA bp P par n ω o plus D j) =
      formalRun (RT.withRq bp P ω o) par D (gpassZ (RT.withRq bp P ω o)) (y0A bp P n ω o plus)
        I1Geom.reg0 (hA bp P par n ω o plus D N) j := by
  intro j hj
  rw [agreement_runStW (RT.withRq bp P ω o) par D _ _ _ N
    (fun i _ => (run_from_startY (o := o) plus D (ruleGate bp (RT.withRq bp P ω o) ω o)
      θ0 K (hypY_withRq bp o h) (SJ.withRq_small bp P ω o hSm) (SJ.withRq_compat bp P ω o hK) i).2.2.2.2.1)
    j hj]
  rw [formalRun_congr_start (RT.withRq bp P ω o) par D (gpassZ (RT.withRq bp P ω o))
    (Y0' := y0A bp P n ω o plus) (F0' := I1Geom.reg0)
    ((strip_startY (RT.withRq bp P ω o) n ω o L par plus).trans rfl)
    (I1OpStart.cc_startReg (RT.withRq bp P ω o) n ω o L par)]

end RunA

section Main
variable (bp : BoxPar) {P : PX.Params} {par : PP.RegParams} {n : Numerics} {C : ℝ} {ω : Disorder}
  {o : ℤ} (plus : Config L) (D : Diag L) (θ0 : ℝ) (K : Count.Consts) (h : HypY P par n C ω)
  (hSm : P.Small θ0) (hK : P.Compat K) (N : ℕ) (ϑ : ℝ → ℝ) (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1)
  (hτ : 0 < bp.τ0) (hε : 0 < P.ε)
include h hSm hK hϑ hτ hε

/-- **T1's run along the rule's history from the canonical start is the rule's run, stripped, with
every gate one** (as `I1WAgree.wRun_rule` / `I1MRule.ident`). -/
theorem ident_A (j : ℕ) (hj : j ≤ N) :
    (runA bp P par n ω o plus D ϑ N j).Y = strip (xA bp P par n ω o plus D j).1 ∧
      (runA bp P par n ω o plus D ϑ N j).F = cc (xA bp P par n ω o plus D j).2 ∧
      AllOneSt (runA bp P par n ω o plus D ϑ N j) := by
  set Pr := RT.withRq bp P ω o with hPr
  set gate : GateRule L := ruleGate bp Pr ω o with hgate
  set X := xA bp P par n ω o plus D with hX
  set H := hA bp P par n ω o plus D N with hH
  set W : WPar := rW bp P par ω o ϑ with hW
  have hA' := agree_xA bp P par n ω o plus D θ0 K h hSm hK N
  have hG : Gated W D ω o (y0A bp P n ω o plus) I1Geom.reg0 H := by
    intro i q hq
    rcases Nat.lt_or_ge i N with hi | hi
    · rw [hH, birthsAt_runHist Pr par (gpassZ Pr) gate X N i hi] at hq
      have hi' := hA' i hi.le
      have hf : (formalRun Pr par D (gpassZ Pr) (y0A bp P n ω o plus) I1Geom.reg0 H i).1 =
          strip (X i).1 := (congrArg Prod.fst hi').symm
      show GapOK W ω o (gpassZ Pr (formalRun Pr par D (gpassZ Pr)
        (y0A bp P n ω o plus) I1Geom.reg0 H i).1) q
      rw [hf, strip_gpassZ]
      exact gapOK_rule_step bp Pr par ϑ ω o hτ hε (X i).1 (X i).2 hq
    · have hnil : birthsAt H i = [] :=
        birthsAt_of_lt fun β hβ => lt_of_lt_of_le (runHist_clock Pr par (gpassZ Pr) gate X N β hβ) hi
      rw [hnil] at hq
      exact absurd hq List.not_mem_nil
  obtain ⟨h1, h2, h3⟩ := wRun_eq (W := W) hϑ D ω o (y0A bp P n ω o plus) I1Geom.reg0 rfl H hG j
  have e := hA' j hj
  refine ⟨?_, ?_, h3⟩
  · rw [h1, ← e]; rfl
  · rw [h2, ← e]; rfl

theorem regDisj_A (j : ℕ) (hj : j ≤ N) : RegDisj (runA bp P par n ω o plus D ϑ N j).F := by
  rw [(ident_A (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj).2.1]
  exact cores_disj_of_k1 (inv_xA bp P par n ω o plus D θ0 K h hSm hK j).2.2.1.k1

omit hϑ hτ hε in
/-- (G3) along the rule's run from `startY` (as `I1MRuleCtl.nest_rX`). -/
theorem nest_xA (j : ℕ) : Nest (xA bp P par n ω o plus D j).2 := by
  induction j with
  | zero => exact nest_runStW_zero (I1OpStart.cc_startReg (RT.withRq bp P ω o) n ω o L par)
  | succ j ih =>
    obtain ⟨-, hR, hwf, hS, hI, hp, -⟩ := inv_xA bp P par n ω o plus D θ0 K h hSm hK j
    have hF := facts (RT.withRq bp P ω o) par (ruleGate bp (RT.withRq bp P ω o) ω o)
      (xA bp P par n ω o plus D j).1 (xA bp P par n ω o plus D j).2 hS hI hp hR
    have hC := clockH_rule (RT.withRq bp P ω o) par (ruleGate bp (RT.withRq bp P ω o) ω o) _ _ hF hwf
      (gc_xA bp P par n ω o plus D j)
    have e := reg_factor (cfg par (xA bp P par n ω o plus D j).1.st.k)
      (oracleG (RT.withRq bp P ω o) (ruleGate bp (RT.withRq bp P ω o) ω o) (gpassZ (RT.withRq bp P ω o))
        (xA bp P par n ω o plus D j).1 (xA bp P par n ω o plus D j).2) (xA bp P par n ω o plus D j).2
    refine nest_of_cc ?_
    show Nest (cc (PP.strongRegLog (cfg par (xA bp P par n ω o plus D j).1.st.k)
      (oracleG (RT.withRq bp P ω o) (ruleGate bp (RT.withRq bp P ω o) ω o) (gpassZ (RT.withRq bp P ω o))
        (xA bp P par n ω o plus D j).1 (xA bp P par n ω o plus D j).2) (xA bp P par n ω o plus D j).2).1)
    rw [e]
    exact nest_step _ _ _ ih hC

/-- T6's `CtlOK` along the rule's history from `startY` (as `I1MRuleCtl.ctlAt_rule`). -/
theorem ctlAt_A (j : ℕ) (hj : j ≤ N) : CtlAt (runA bp P par n ω o plus D ϑ N j) := by
  have hF := (ident_A (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj).2.1
  have hwf := (inv_xA bp P par n ω o plus D θ0 K h hSm hK j).2.2.1
  apply ctlOK_free
  apply coreList_pairwise
  · rw [hF]
    exact nest_xA (o := o) bp plus D θ0 K h hSm hK j
  · rw [hF]
    exact fun Pc hPc => (hwf.k3 Pc hPc).1

omit h hSm hK hϑ hτ hε in
theorem bs_A (j : ℕ) (hj : j < N) :
    birthsAt (hA bp P par n ω o plus D N) j =
      bsG (RT.withRq bp P ω o) par (ruleGate bp (RT.withRq bp P ω o) ω o) (gpassZ (RT.withRq bp P ω o))
        (xA bp P par n ω o plus D j).1 (xA bp P par n ω o plus D j).2 :=
  birthsAt_runHist _ _ _ _ _ N j hj

/-- (X2) along the rule's history from `startY` (as `I1MRuleCore.tabCoh_rRun`; the start from
`FC.tabCoh_startY`). -/
theorem tabCoh_A (j : ℕ) (hj : j ≤ N) :
    TabCoh (runA bp P par n ω o plus D ϑ N j).Y.st (runA bp P par n ω o plus D ϑ N j).F := by
  induction j with
  | zero => exact tabCoh_startY (RT.withRq bp P ω o) n (SB.mask n ω) ω o L plus _ rfl
  | succ j ih =>
    have hT := ih (by omega)
    obtain ⟨hG, hR, hwf, hS, hI, hp, hH⟩ := inv_xA bp P par n ω o plus D θ0 K h hSm hK j
    have hF := facts (RT.withRq bp P ω o) par (ruleGate bp (RT.withRq bp P ω o) ω o)
      (xA bp P par n ω o plus D j).1 (xA bp P par n ω o plus D j).2 hS hI hp hR
    have hC : I1TStep.ClockH (runA bp P par n ω o plus D ϑ N j).F (birthsAt (hA bp P par n ω o plus D N) j) := by
      rw [(ident_A (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j (by omega)).2.1,
        bs_A (o := o) bp plus D N j (by omega)]
      exact clockH_rule _ par _ _ _ hF hwf (gc_xA bp P par n ω o plus D j)
    exact I1TStep.tabCoh_opStep D (I1TPass.tabCoh_cpassZ _ _ hT) hC

/-- The gap invariant along the rule's history from `startY` (as `I1MRuleCore.tabGap_rRun`). -/
theorem tabGap_A (j : ℕ) (hj : j ≤ N) : TabGap (runA bp P par n ω o plus D ϑ N j) := by
  induction j with
  | zero =>
    intro Pc hPc
    have e : (runA bp P par n ω o plus D ϑ N 0).F.cores = [] := by
      show (cc I1Geom.reg0).cores = []
      rfl
    rw [e] at hPc
    exact absurd hPc List.not_mem_nil
  | succ j ih =>
    obtain ⟨hY, hF, h1⟩ := ident_A (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j (by omega)
    obtain ⟨-, hR, hwf, hS, hI, hp, hH⟩ := inv_xA bp P par n ω o plus D θ0 K h hSm hK j
    exact tabGap_at (RT.withRq bp P ω o) par bp ϑ D hτ hε _ _ _ hY hF h1 _
      (bs_A (o := o) bp plus D N j (by omega)) hS hI hp hR hwf
      (gc_xA bp P par n ω o plus D j) hH
      (tabCoh_A (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j (by omega)) (ih (by omega))

/-- T6's `CoreOK` along the rule's history from `startY` (as `I1MRuleCore.coreAt_rule`). -/
theorem coreAt_A (j : ℕ) (hj : j ≤ N) : CoreAt (runA bp P par n ω o plus D ϑ N j) := by
  obtain ⟨hY, hF, h1⟩ := ident_A (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj
  obtain ⟨hG, hR, hwf, -⟩ := inv_xA bp P par n ω o plus D θ0 K h hSm hK j
  exact coreAt_at (RT.withRq bp P ω o) par _ _ _ hY hF h1 hG hR hwf
    (tabCoh_A (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj)
    (tabGap_A (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj)

/-- The split agreement along the rule's history from `startY` (as `I1MRule.split_rule`). -/
theorem split_A (par' : I1FRun.Params) (j : ℕ) (hj : j ≤ N) :
    SplitAgree par' (runA bp P par n ω o plus D ϑ N j).Y (runA bp P par n ω o plus D ϑ N j).F
      (runA bp P par n ω o plus D ϑ N j).gt :=
  I1KRun.splitAgree_clock par' (rW bp P par ω o ϑ) D ω o (y0A bp P n ω o plus) I1Geom.reg0
    (hA bp P par n ω o plus D N) j (I1VAlong.FBf_of_gates_one _ _ fun _ => rfl)
    (regDisj_A (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj)
    (ctlAt_A (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj)
    (coreAt_A (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj)

/-- **`wRunC` is T1's run along the rule's history from the canonical start**, every clock `≤ N`,
when no record is refused along the rule's run before `N`. -/
theorem wRunC_eq_runA (par' : I1FRun.Params)
    (hNR : ∀ i < N, I1JPass.NoRef (RT.withRq bp P ω o) (xA bp P par n ω o plus D i).1.st) :
    ∀ j ≤ N, wRunC par' (rW bp P par ω o ϑ) D ω o (y0A bp P n ω o plus) I1Geom.reg0
      (hA bp P par n ω o plus D N) j = runA bp P par n ω o plus D ϑ N j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [wRunC_succ, ih (by omega)]
    show wStepC par' (rW bp P par ω o ϑ) D ω o _ (runA bp P par n ω o plus D ϑ N j) =
      wStep (rW bp P par ω o ϑ) D ω o _ (runA bp P par n ω o plus D ϑ N j)
    obtain ⟨hY, -, h1⟩ := ident_A (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j (by omega)
    have hs := split_A (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' j (by omega)
    have hnr : I1JPass.NoRef (rW bp P par ω o ϑ).P (runA bp P par n ω o plus D ϑ N j).Y.st := by
      rw [hY]
      exact hNR j (by omega)
    have hp : wPassC par' (rW bp P par ω o ϑ) (runA bp P par n ω o plus D ϑ N j) =
        wPass (rW bp P par ω o ϑ) (runA bp P par n ω o plus D ϑ N j) := by
      unfold wPassC wPass
      rw [I1WTAgree.compPrimT_eq _ hs, I1WPrim.compPrim_allOne _ h1, cpassC_rulePrim,
        I1WPass.cpassZ_rule]
      exact I1JPass.gpassF_eq_of_noRef _ hnr
    unfold wStepC wStep
    rw [hp]

/-- **(A1) for `wRunC`** in the form of `FC.wRunC_rule`. -/
theorem wRunC_rule_A (par' : I1FRun.Params)
    (hNR : ∀ i < N, I1JPass.NoRef (RT.withRq bp P ω o) (xA bp P par n ω o plus D i).1.st) :
    ∀ j ≤ N,
      stripPair (xA bp P par n ω o plus D j) =
        ((wRunPC par' (rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus
            (hA bp P par n ω o plus D N) j).Y,
          (wRunPC par' (rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus
            (hA bp P par n ω o plus D N) j).F) ∧
      AllOneSt (wRunPC par' (rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus
        (hA bp P par n ω o plus D N) j) := by
  intro j hj
  have e : wRunPC par' (rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus (hA bp P par n ω o plus D N) j =
      runA bp P par n ω o plus D ϑ N j :=
    wRunC_eq_runA (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' hNR j hj
  rw [e]
  obtain ⟨hY, hF, h1⟩ := ident_A (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj
  exact ⟨by rw [hY, hF]; rfl, h1⟩

end Main

end PX.FC
