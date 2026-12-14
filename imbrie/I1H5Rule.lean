import imbrie.I1H5Run
import imbrie.I1WTRule
import imbrie.I1OpStep
import imbrie.I1TCover
import imbrie.I1MRule

/-!
# I1H5Rule: (H5) along the rule's own history, and W11 (c), W12 for the corrected run with no
hypothesis beyond those of `wRun_rule` (worker T9, H-3)

Objects: T7's `I1MRule.rX` (the rule's run from the prefix), `rH N` (its history), `rRun ϑ N` (T1's `𝔚`
from the prefix at the rule's mask along `rH N`), T8's `I1WTRun.wRunPT` (the corrected run, the paper's
`𝔚`), all at the hypotheses of `I1WAgree.wRun_rule`: `SB.Hyp P par n C ω`, `P.Small θ0`, `P.Compat K`,
`ϑ = 1` on `(−∞, 1/4]`, `0 < bp.τ0`, `0 < P.ε`. Log: `imbrie/I1H5_log.md`.

* `fstep_at`, `fstep_rule`: what the step of the invariant reads (`I1H5Frame.FStep`: T5's `ClockH`,
  (F-a), (BL), (S1), cell = guard) at every clock `< N` of `rRun`, derived from the rule's invariants as
  in T7's `I1MRule.stepH_rule` (whose only underived field was (H5)).
* **`hctx_rule`**: T4's (H5) at every birth of every clock `< N` of the rule's own history, in exactly
  the form of the input `hctx` of T8's `I1WTRule.*_ruleH5T`.
* **`w12_ruleNoH5T`, `w11c_ruleNoH5T`** (the corrected run `wRunPT`): W12 and W11 (c) at every clock
  `≤ N` of the rule's own history, under the hypotheses of `wRun_rule` and `par'.ϑ = ϑ` only.
  Conclusions verbatim those of `I1WTRule.*_ruleH5T`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1H5Rule

open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1TCover I1MRule
open Birth.Stage (Numerics)

variable {L : ℕ}

/-- **The step hypotheses of the invariant at a clock of the rule's run** (state `Y`, register `R`; the
completed pass is `gpassZ` there, stripped), from the rule's invariants: T7's `stepH_rule` without its
(H5) field. -/
theorem fstep_ruleState (P : PX.Params) (par : PP.RegParams) {ω : Disorder} {o : ℤ} (bp : BoxPar)
    (Y : GState L) (R : PP.Reg) {k : ℕ} (hS : Sched P par)
    (hI : InterWF P ω o (gpassZ P Y).inter) (hp : PendInter P (gpassZ P Y)) (hR : RInv par Y R)
    (hwf : PP.WFReg par k R) (hgc : GC R) (hH : GHist P ω o (gpassZ P Y).st)
    (hT : TabCoh (strip (gpassZ P Y)).st (cc R)) :
    I1H5Frame.FStep P (cfg par Y.st.k) (strip (gpassZ P Y)) (cc R) (bsG P par (ruleGate bp P ω o) (gpassZ P) Y R) := by
  have hF := facts P par (ruleGate bp P ω o) Y R hS hI hp hR
  have hC := clockH_rule P par (ruleGate bp P ω o) Y R hF hwf hgc
  have hO := opH_rule P par (ruleGate bp P ω o) Y R ⟨P, par, bp, fun _ => 1⟩ rfl hS hI hp hR hwf.k1 hH
  have hreg : commitBs (cfg par Y.st.k) (cc R) (bsG P par (ruleGate bp P ω o) (gpassZ P) Y R) =
      cc (regG P par (ruleGate bp P ω o) (gpassZ P) Y R) :=
    (reg_factor (cfg par Y.st.k) (oracleG P (ruleGate bp P ω o) (gpassZ P) Y R) R).symm
  have hd' : (commitBs (cfg par Y.st.k) (cc R)
      (bsG P par (ruleGate bp P ω o) (gpassZ P) Y R)).cells.Pairwise (fun c c' => ¬ c.Meets c') := by
    rw [hreg, cc_cells]
    exact regInv_cells_disjoint hF.wf
  have hcell := I1TAdm.cellS_of (L := L) hC hd'
  have hFA : I1VFrame.FA (strip (gpassZ P Y)).st := hI.j1.gate
  have hL := I1TAdmOp.birthLoc_of (W := ⟨P, par, bp, fun _ => 1⟩) (Z := strip (gpassZ P Y)) (F := cc R)
    (c := cfg par Y.st.k) (bs := bsG P par (ruleGate bp P ω o) (gpassZ P) Y R) hC hT hO hcell
  have hCo := I1TAdm.coarsen_of (Z := strip (gpassZ P Y)) (F := cc R) (c := cfg par Y.st.k)
    (bs := bsG P par (ruleGate bp P ω o) (gpassZ P) Y R) (partOK_rule P par Y R hR) hd'
  exact ⟨hC, hFA, hL, hCo, hcell⟩

/-- **The step hypotheses of the invariant at a state of `𝔚` that is a stripped state of the rule's run**
(all gates one). -/
theorem fstep_at (P : PX.Params) (par : PP.RegParams) {ω : Disorder} {o : ℤ} (bp : BoxPar)
    (ϑ : ℝ → ℝ) (x : I1WRun.WSt L) (Y : GState L) (R : PP.Reg) (hY : x.Y = strip Y) (hFx : x.F = cc R)
    (h1 : I1WAgree.AllOneSt x) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (hbs : bs = bsG P par (ruleGate bp P ω o) (gpassZ P) Y R) {k : ℕ} (hS : Sched P par)
    (hI : InterWF P ω o (gpassZ P Y).inter) (hp : PendInter P (gpassZ P Y)) (hR : RInv par Y R)
    (hwf : PP.WFReg par k R) (hgc : GC R) (hH : GHist P ω o (gpassZ P Y).st)
    (hT : TabCoh (I1WRun.wPass ⟨P, par, bp, ϑ⟩ x).st x.F) :
    I1H5Frame.FStep P (cfg par x.Y.st.k) (I1WRun.wPass ⟨P, par, bp, ϑ⟩ x) x.F bs := by
  obtain ⟨xY, xF, xgt⟩ := x
  simp only at hY hFx
  subst hY hFx hbs
  rw [wPass_eq P par bp ϑ Y R xgt h1] at hT ⊢
  exact fstep_ruleState P par bp Y R hS hI hp hR hwf hgc hH hT

section Rule
variable (bp : BoxPar) {P : PX.Params} {par : PP.RegParams} {n : Numerics} {C : ℝ} {ω : Disorder}
  {o : ℤ} (plus : Config L) (D : Diag L) (θ0 : ℝ) (K : Count.Consts) (h : SB.Hyp P par n C ω)
  (hSm : P.Small θ0) (hK : P.Compat K) (N : ℕ) (ϑ : ℝ → ℝ) (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1)
  (hτ : 0 < bp.τ0) (hε : 0 < P.ε)
include h hSm hK hϑ hτ hε

/-- The step hypotheses of the invariant at every clock `< N` of `𝔚` along the rule's own history. -/
theorem fstep_rule (j : ℕ) (hj : j < N) :
    I1H5Frame.FStep (rW bp P par ω o ϑ).P (cfg (rW bp P par ω o ϑ).par (rRun bp P par n ω o plus D ϑ N j).Y.st.k)
      (I1WRun.wPass (rW bp P par ω o ϑ) (rRun bp P par n ω o plus D ϑ N j)) (rRun bp P par n ω o plus D ϑ N j).F
      (I1OpRun.birthsAt (rH bp P par n ω o plus D N) j) := by
  obtain ⟨hY, hF, h1⟩ := ident (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj.le
  obtain ⟨-, hR, hwf, hS, hI, hp, hH⟩ := inv_rX bp P par n ω o plus D θ0 K h hSm hK j
  exact fstep_at (RT.withRq bp P ω o) par bp ϑ _ _ _ hY hF h1 _
    (I1MRuleCore.bs_rule (o := o) bp plus D N j hj) hS hI hp hR hwf (gc_rX bp P par n ω o plus D j) hH
    (I1TPass.tabCoh_cpassZ _ _
      (I1MRuleCore.tabCoh_rRun (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj.le))

/-- **(H5) along the rule's own history** (H-3): at every birth of every clock `< N`, the frame after the
completed pass splits as T4's `CtxSplit` — the input `hctx` of T8's `*_ruleH5T`,
now a theorem under the hypotheses of `wRun_rule` alone. -/
theorem hctx_rule : ∀ j < N, ∀ τ : TIx L (I1OpRun.birthsAt (rH bp P par n ω o plus D N) j),
    I1UGate.CtxSplit ((I1WRun.wPass (rW bp P par ω o ϑ) (rRun bp P par n ω o plus D ϑ N j)).st.S : Op L)
      (clip L (tB τ)) (clip L (I1VCompose.tS τ)) :=
  I1H5Run.ctx_wRun (rW bp P par ω o ϑ) D ω o (rY0 bp P n ω o plus) I1Geom.reg0
    (rH bp P par n ω o plus D N) (I1H5Frame.frameInv_gatesOne _ _ fun _ => rfl) N
    (fun i hi => fstep_rule bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε i hi)

/-! ## The corrected run `wRunPT` (the paper's `𝔚`) at the rule's own history -/

variable (par' : I1FRun.Params) (hϑ' : par'.ϑ = ϑ)
include hϑ'

/-- **W12 for the corrected run at the rule's own history**, clocks `≤ N`, hypotheses of `wRun_rule`
only (T8's `w12_ruleH5T` with `hctx_rule`). -/
theorem w12_ruleNoH5T (j : ℕ) (hj : j ≤ N) :
    let x := I1WTRun.wRunPT par' (rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus
      (rH bp P par n ω o plus D N) j
    (∀ i, (I1OpPhys.phys x.Y.st (x.Y.st.ord.entry i).op).IsHermitian) ∧
      (∀ q, (I1OpPhys.phys x.Y.st (x.Y.st.pend.entry q).op).IsHermitian) ∧
      (∀ k, (I1OpPhys.phys x.Y.st (x.Y.st.atom k).op).IsHermitian) :=
  I1WTRule.w12_ruleH5T bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' hϑ'
    (hctx_rule (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε) j hj

/-- **W11 (c) for the corrected run at the rule's own history**, clocks `≤ N`, hypotheses of
`wRun_rule` only. -/
theorem w11c_ruleNoH5T (j : ℕ) (hj : j ≤ N) {Pc : PP.Core}
    (hPc : Pc ∈ regIn (L := L) (I1WTRun.wRunPT par' (rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus
      (rH bp P par n ω o plus D N) j).F) :
    let x := I1WTRun.wRunPT par' (rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus
      (rH bp P par n ω o plus D N) j
    (tabSum x.Y.st (clip L Pc.iv)).IsHermitian ∧ I1FTens.Loc (clip L Pc.guard) (tabSum x.Y.st (clip L Pc.iv)) ∧
      (∀ i : Fin L, (∀ Pc' ∈ x.F.cores, i ∉ clip L Pc'.iv) →
        Commute (tabSum x.Y.st (clip L Pc.iv)) (I1FTens.Zs i)) ∧
      (∀ Pc' ∈ regIn (L := L) x.F, clip L Pc'.iv ⊆ clip L Pc.guard \ clip L Pc.iv →
        Commute (tabSum x.Y.st (clip L Pc.iv)) (tabSum x.Y.st (clip L Pc'.iv)) ∧
        ((x.gt Pc'.iv).1 = 0 → I1FTens.Loc (clip L Pc'.iv)ᶜ (tabSum x.Y.st (clip L Pc.iv)))) ∧
      (∃ bf : I1FRun.BlockForm (clip L Pc.iv) (clip L Pc.guard \ clip L Pc.iv)
          (tabSum x.Y.st (clip L Pc.iv)),
        (∀ y, I1TRun.BicommW x.Y x.F x.gt (clip L Pc.guard \ clip L Pc.iv) (bf.E y)) ∧
        ((x.gt Pc.iv).1 ≠ 0 → ∀ y a a', a ≠ a' → (x.gt Pc.iv).2 < |bf.lam y a - bf.lam y a'|)) ∧
      (∀ bf : I1FRun.BlockForm (clip L Pc.iv) (clip L Pc.guard \ clip L Pc.iv)
          (tabSum x.Y.st (clip L Pc.iv)),
        (x.gt Pc.iv).1 = par'.ϑ (I1Gate.gateSum (I1FRun.pGate (clip L Pc.iv) (clip L Pc.guard \ clip L Pc.iv))
          (x.gt Pc.iv).2 bf.lam)) :=
  I1WTRule.w11c_ruleH5T bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' hϑ'
    (hctx_rule (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε) j hj hPc

end Rule

/-- **Non-vacuity of the hypotheses** (T1's example for `wRun_rule`, as in T8's `I1WTRule`): at the legal
parameters `PJ` of `SJ` on the witness sample `ω1`, with any box constants with `τ_0 > 0`, the
headlines above apply; here W12 for the corrected run. -/
example (bp : BoxPar) (hτ : 0 < bp.τ0) (plus : Config 1) (D : Diag 1) (N : ℕ) :=
  w12_ruleNoH5T bp (o := 0) plus D PX.RunInst.θ0 PX.RunInst.K0
    (PX.SJ.legal_params PX.SJ.ω1 PX.SJ.ω1_unit).1 (PX.SJ.legal_params PX.SJ.ω1 PX.SJ.ω1_unit).2.2.1
    (PX.SJ.legal_params PX.SJ.ω1 PX.SJ.ω1_unit).2.2.2.1 N I1FInst.theta0 I1FInst.par0.ϑ_one hτ
    PX.SJ.εJ_pos I1FInst.par0 rfl

end I1H5Rule
