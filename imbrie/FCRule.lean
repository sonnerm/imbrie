import imbrie.FCF1Run
import imbrie.FCV1Birth
import imbrie.FCA1Rule

/-!
# FCRule · the rule's run from the canonical start; Theorem A for `wRunC` (FC round)

Design: `FC_design.md` §§1–3. Everything here is about the run from the canonical start
`I1YDefs.startY` at the rule's window `RT.withRq bp P ω o` and gate `RP.ruleGate`.

* `rXY`, `rHY`: the rule's actual run from `startY` and its history (`I1MRule.rX`, `rH` with
  `SB.start` replaced by `startY`).
* **(A1) `wRunC_rule`**: Theorem A for `wRunC`, tier 3, from the canonical start.
* **(F1) `formalRun_F`**: the round's `I1OpRun.formalRun` with the pass `gpassF`, after
  `stripW`, is `I1JPass.opRunF` (as `I1FHBridge.formalRun_FH` for `gpassZ`).
* **(V1) `nv_birthY`**: a birth of the rule's run from the canonical start at `SJ.PJ`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.FC

open MBL ImbrieModel PX PX.PW PX.RS PX.RP PX.SB
open Birth.Stage (Numerics)

variable {L : ℕ}

section Run
variable (bp : BoxPar) (P : PX.Params) (par : PP.RegParams) (n : Numerics) (ω : Disorder) (o : ℤ)
  (plus : Config L) (D : Diag L)

/-- **The rule's run from the canonical start** at the rule's window and gate. -/
abbrev rXY : ℕ → GState L × PP.Reg :=
  runStW (RT.withRq bp P ω o) par D (ruleGate bp (RT.withRq bp P ω o) ω o)
    (I1YDefs.startY (RT.withRq bp P ω o) n ω o L par plus) (startReg (RT.withRq bp P ω o) n ω o L par)

/-- The history of its first `N` steps. -/
abbrev rHY (N : ℕ) : I1Hist.Hist :=
  I1OpRun.runHist (RT.withRq bp P ω o) par (gpassZ (RT.withRq bp P ω o)) (ruleGate bp (RT.withRq bp P ω o) ω o)
    (rXY bp P par n ω o plus D) N

end Run

/-! ## Theorem A for `wRunC` -/

section A
variable (bp : BoxPar) {P : PX.Params} {par : PP.RegParams} {n : Numerics} {C : ℝ} {ω : Disorder}
  {o : ℤ} (plus : Config L) (D : Diag L) (θ0 : ℝ) (K : Count.Consts) (h : HypY P par n C ω)
  (hSm : P.Small θ0) (hK : P.Compat K) (N : ℕ) (ϑ : ℝ → ℝ) (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1)
  (hτ : 0 < bp.τ0) (hε : 0 < P.ε) (par' : I1FRun.Params)
include h hSm hK hϑ hτ hε

/-- **(A1) Theorem A for the completed run `wRunC`, tier 3, from the canonical start**: if no record
is refused along the rule's actual run from `startY` before `N`, then at every step `j ≤ N` the actual
run, stripped, is the canonical completed run `wRunPC` at the rule's mask along the run's own history,
and every current core has `χ_B = 1`. -/
theorem wRunC_rule
    (hNR : ∀ i < N, I1JPass.NoRef (RT.withRq bp P ω o) (rXY bp P par n ω o plus D i).1.st) :
    ∀ j ≤ N,
      I1OpStep.stripPair (rXY bp P par n ω o plus D j) =
        ((wRunPC par' (I1MRule.rW bp P par ω o ϑ) D n (mask n ω) ω o plus
            (rHY bp P par n ω o plus D N) j).Y,
          (wRunPC par' (I1MRule.rW bp P par ω o ϑ) D n (mask n ω) ω o plus
            (rHY bp P par n ω o plus D N) j).F) ∧
      I1WAgree.AllOneSt (wRunPC par' (I1MRule.rW bp P par ω o ϑ) D n (mask n ω) ω o plus
        (rHY bp P par n ω o plus D N) j) := by
  exact wRunC_rule_A (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' hNR

end A

/-! ## The formal run -/

/-- **(F1) The round's formal run with the pass of (f3) is the canonical formal run `opRunF`** after
`stripW` (as `I1FHBridge.formalRun_FH` for `gpassZ`), from a start at PX clock `1`, along a history
sorted by clock. -/
theorem formalRun_F (P : PX.Params) (par : PP.RegParams) (D : Diag L) (Y0 : GState L)
    (F0 : PP.Reg) (hk : Y0.st.k = 1) {H : I1Hist.Hist} (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) :
    ∀ j, FH.stripW (I1OpRun.formalRun P par D (I1JPass.gpassF P) Y0 F0 H j).1 =
        I1JPass.opRunF P D (FH.FPar.ofReg par).a (FH.stripW Y0) (FH.Reg.cc F0) H j ∧
      FH.Reg.cc (I1OpRun.formalRun P par D (I1JPass.gpassF P) Y0 F0 H j).2 =
        FH.fRegFrom (FH.FPar.ofReg par).a (FH.Reg.cc F0) H j := by
  exact formalRun_F_aux P par D Y0 F0 hk hs

/-! ## Non-vacuity with a birth -/

/-- **(V1) A birth of the rule's run from the canonical start** at T10's sample (`SJ.PJ`, `parP1`, the
hard one-site sample `ωh`, `bpB`, `Diag.spectral`): the history of the first step records exactly the
birth of `I1NV.nv_birth`, and no record is refused at clock 0. -/
theorem nv_birthY :
    I1OpRun.birthsAt (rHY I1NV.bpB SJ.PJ PX.RP.NVP.parP1 SJ.nJ I1NVGate.ωh 0 (0 : Config 1) (Diag.spectral 1) 1) 0 =
        [(I1NVReg.I00, I1NVReg.B28, I1NVReg.B28)] ∧
      I1JPass.NoRef (RT.withRq I1NV.bpB SJ.PJ I1NVGate.ωh 0)
        (rXY I1NV.bpB SJ.PJ PX.RP.NVP.parP1 SJ.nJ I1NVGate.ωh 0 (0 : Config 1) (Diag.spectral 1) 0).1.st :=
  V1.nv_birthY_gen I1NV.bpB (0 : Config 1) (by norm_num [I1NV.bpB]) (by norm_num [I1NV.bpB])
    (Diag.spectral 1)

end PX.FC
