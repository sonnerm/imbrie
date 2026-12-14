import imbrie.GFStart
import imbrie.FCRule
import imbrie.GFN1

/-!
# GFRule · the hypotheses of `GFOp` hold along the rule's own history (GF round, non-vacuity)

Design: `GF_design.md` §5. Work order: `GF_workorder.md` items N1, N3.

Along the rule's actual history from the canonical start (`FCA1Rule.hA`), under the hypotheses of
Theorem A for `wRunC` (`FCA1Rule.wRunC_eq_runA`) and "no record refused", the completed run from
`fstartY` at the rule's mask satisfies `AdmC` (N1, `admC_rule`): (A1), (A4), (A5) and the register
clauses as in upstream's `FH.adm_of_run`; (A2) because the rule's births carry G5's guard computed on
the rule's state after `gpassZ` (`I1WAgree.births_guard`), which is the state of `wRunC` after
`wPassC` there (`wRunC_eq_runA`, `ident_A` and the pass identity in its proof); (A3) because the rule's
gate passes only with a hard site in `boxB = boxS` of the computed guard. With the start (`GFStart`),
`Sched` and `Valid` from `Hyp`: every hypothesis of `GFOp.opH_wRunC` but the supports (`hyps_rule`).
At `SJ.PJ` with the birth of `FC.nv_birthY` (one birth at clock `0`, `B = [−28, 28]` meeting `Λ = {0}`):
`nv_GF_PJ` (N3).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.GF

open MBL ImbrieModel PX.RS PX.RP PX.FC
open Birth.Stage (Numerics)

section Main
variable (bp : BoxPar) {P : PX.Params} {par : PP.RegParams} {n : Numerics} {C : ℝ} {ω : Disorder}
  {o : ℤ} {L : ℕ} (plus : Config L) (D : Diag L) (θ0 : ℝ) (K : Count.Consts) (h : HypY P par n C ω)
  (hSm : P.Small θ0) (hK : P.Compat K) (N : ℕ) (ϑ : ℝ → ℝ) (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1)
  (hτ : 0 < bp.τ0) (hε : 0 < P.ε)
include h hSm hK hϑ hτ hε

/-- **N1. The rule's own history is `AdmC` for the completed run** from the canonical start at the
rule's mask, when no record is refused along the rule's run before `N`. -/
theorem admC_rule (par' : I1FRun.Params)
    (hNR : ∀ i < N, I1JPass.NoRef (RT.withRq bp P ω o) (xA bp P par n ω o plus D i).1.st) :
    AdmC par' (I1MRule.rW bp P par ω o ϑ) D ω o (y0A bp P n ω o plus) I1Geom.reg0 (hA bp P par n ω o plus D N) :=
  admC_rule' bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' hNR

/-- **Every hypothesis of `opH_wRunC` but the supports holds along the rule's own history.** -/
theorem hyps_rule (par' : I1FRun.Params)
    (hNR : ∀ i < N, I1JPass.NoRef (RT.withRq bp P ω o) (xA bp P par n ω o plus D i).1.st) :
    AdmC par' (I1MRule.rW bp P par ω o ϑ) D ω o (y0A bp P n ω o plus) I1Geom.reg0 (hA bp P par n ω o plus D N) ∧
      StartM (I1MRule.rW bp P par ω o ϑ).P (y0A bp P n ω o plus) I1Geom.reg0 ∧
      Sched (I1MRule.rW bp P par ω o ϑ).P (I1MRule.rW bp P par ω o ϑ).par ∧ (I1MRule.rW bp P par ω o ϑ).P.Valid := by
  have h' := SJ.withRq_hyp bp P ω o h.hyp
  exact ⟨admC_rule bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' hNR,
    startM_fstartY (hypY_withRq bp o h) o L plus, h'.sched, h'.valid⟩

end Main

/-- **N3. Non-vacuity with a birth**: at `SJ.PJ`, one site, the sample `ωh`, every hypothesis of
`opH_wRunC` but the supports holds along the rule's history of one step, which has the birth
`(I00, B28, B28)` at clock `0` (`B28 ∩ Λ ≠ ∅`). -/
theorem nv_GF_PJ (par' : I1FRun.Params) :
    AdmC par' (I1MRule.rW I1NV.bpB SJ.PJ PX.RP.NVP.parP1 I1NVGate.ωh 0 (fun _ => 1)) (Diag.spectral 1)
        I1NVGate.ωh 0 (y0A I1NV.bpB SJ.PJ SJ.nJ I1NVGate.ωh 0 (0 : Config 1)) I1Geom.reg0
        (hA I1NV.bpB SJ.PJ PX.RP.NVP.parP1 SJ.nJ I1NVGate.ωh 0 (0 : Config 1) (Diag.spectral 1) 1) ∧
      StartM (I1MRule.rW I1NV.bpB SJ.PJ PX.RP.NVP.parP1 I1NVGate.ωh 0 (fun _ => 1)).P
        (y0A I1NV.bpB SJ.PJ SJ.nJ I1NVGate.ωh 0 (0 : Config 1)) I1Geom.reg0 ∧
      Sched (I1MRule.rW I1NV.bpB SJ.PJ PX.RP.NVP.parP1 I1NVGate.ωh 0 (fun _ => 1)).P PX.RP.NVP.parP1 ∧
      (I1MRule.rW I1NV.bpB SJ.PJ PX.RP.NVP.parP1 I1NVGate.ωh 0 (fun _ => 1)).P.Valid ∧
      I1OpRun.birthsAt (hA I1NV.bpB SJ.PJ PX.RP.NVP.parP1 SJ.nJ I1NVGate.ωh 0 (0 : Config 1)
        (Diag.spectral 1) 1) 0 = [(I1NVReg.I00, I1NVReg.B28, I1NVReg.B28)] := by
  have hY : HypY SJ.PJ PX.RP.NVP.parP1 SJ.nJ 1 I1NVGate.ωh := hypY_PJ I1ZInvInst.ωhard_unit
  obtain ⟨-, hSm, hK, hε⟩ := I1NV.hyp_h
  have hτ : 0 < I1NV.bpB.τ0 := by norm_num [I1NV.bpB]
  have hV := nv_birthY
  have hNR : ∀ i < 1, I1JPass.NoRef (RT.withRq I1NV.bpB SJ.PJ I1NVGate.ωh 0)
      (xA I1NV.bpB SJ.PJ PX.RP.NVP.parP1 SJ.nJ I1NVGate.ωh 0 (0 : Config 1) (Diag.spectral 1) i).1.st := by
    intro i hi
    obtain rfl : i = 0 := by omega
    exact hV.2
  obtain ⟨h1, h2, h3, h4⟩ := hyps_rule I1NV.bpB (0 : Config 1) (Diag.spectral 1) RunInst.θ0 RunInst.K0 hY
    hSm hK 1 (fun _ => 1) (fun _ _ => rfl) hτ hε par' hNR
  exact ⟨h1, h2, h3, h4, hV.1⟩

end PX.GF
