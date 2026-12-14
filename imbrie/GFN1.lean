import imbrie.GFDefs
import imbrie.FCA1Rule
import imbrie.I1FHBridge

/-!
# GFN1 · N1: the rule's own history is `AdmC` for the completed run (GF round)

Work order `GF_workorder.md` item N1; log `GF_N1_log.md`. Statement copy of `GFRule.admC_rule`
(`admC_rule'`), imported by `GFRule`.

Route: upstream's T1-4 `FH.run_adm` on the rule's run from `startY` (oracles admissible by
`RS.rule_admissible`, registers `WFReg`, the gate implies `FH.hardRule` because the rule's gate
contains `hardB`, whose box at PX clock `1 + i` is `hardRule`'s box at `k0 = 1`, rule clock `i`); the
history is `hA` by `I1FHBridge.runHist_FH`; the start register is empty (`FH.startReg_cc`). Then the
guard oracle is changed (`FH.Adm.congr_guard`) from the rule's `guardIv (gpassZ X_k) R_k` to `gC`:
`wRunC = runA` up to `N` (`FCA1Rule.wRunC_eq_runA`), `runA k` is the stripped rule state with every
gate one (`ident_A`), and the completed pass there is `gpassZ` (the pass identity of
`wRunC_eq_runA`, redone here: `compPrimT_eq`, `compPrim_allOne`, `cpassC_rulePrim`,
`gpassF_eq_of_noRef`).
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

/-- **N1** (statement of `GFRule.admC_rule`). -/
theorem admC_rule' (par' : I1FRun.Params)
    (hNR : ∀ i < N, I1JPass.NoRef (RT.withRq bp P ω o) (xA bp P par n ω o plus D i).1.st) :
    AdmC par' (I1MRule.rW bp P par ω o ϑ) D ω o (y0A bp P n ω o plus) I1Geom.reg0 (hA bp P par n ω o plus D N) := by
  set Pr := RT.withRq bp P ω o with hPr
  set gate : GateRule L := ruleGate bp Pr ω o with hgate
  set Y0 := I1YDefs.startY Pr n ω o L par plus with hY0
  set R0 := SB.startReg Pr n ω o L par with hR0
  set X := xA bp P par n ω o plus D with hX
  have hXr : ∀ i, X i = runStW Pr par D gate Y0 R0 i := fun i => rfl
  have hrun := fun i => run_from_startY (o := o) plus D gate θ0 K (hypY_withRq bp o h)
    (SJ.withRq_small bp P ω o hSm) (SJ.withRq_compat bp P ω o hK) i
  have hk : ∀ i, (runStW Pr par D gate Y0 R0 i).1.st.k = i + 1 := fun i => (hrun i).1
  have hinv := fun i => inv_xA bp P par n ω o plus D θ0 K h hSm hK i
  -- the oracles of the run
  set orc : ℕ → PP.Oracle := fun i => oracleG Pr gate (gpassZ Pr) (runStW Pr par D gate Y0 R0 i).1
    (runStW Pr par D gate Y0 R0 i).2 with horc
  have hlog : ∀ i, regLogG Pr par gate (gpassZ Pr) (runStW Pr par D gate Y0 R0 i).1
      (runStW Pr par D gate Y0 R0 i).2 =
      PP.strongRegLog (par.cfg i) (orc i) (runStW Pr par D gate Y0 R0 i).2 := by
    intro i
    unfold regLogG
    rw [hk i]
    rfl
  have hO : ∀ i, (orc i).Admissible (par.cfg i) (runStW Pr par D gate Y0 R0 i).2 := by
    intro i
    obtain ⟨-, hR, -, hS, hI, -, -⟩ := hinv i
    have hadm := PX.RS.rule_admissible (rpstGate Pr gate (runStW Pr par D gate Y0 R0 i).1) hS
      (rpst_interWF hI) hR
    rw [hk i] at hadm
    exact hadm
  have hgt : ∀ i C B, (orc i).gate C B = true →
      PX.FH.hardRule bp Pr ω o L 1 i ((orc i).guard B) = true := by
    intro i C B hg
    have h1 : hardB bp Pr ω o (gpassZ Pr (runStW Pr par D gate Y0 R0 i).1)
        (runStW Pr par D gate Y0 R0 i).2 B = true := by
      have h2 : ruleGate bp Pr ω o (gpassZ Pr (runStW Pr par D gate Y0 R0 i).1)
          (runStW Pr par D gate Y0 R0 i).2 C B = true := hg
      unfold ruleGate gapGate at h2
      exact (Bool.and_eq_true_iff.1 h2).1
    have hk' : (gpassZ Pr (runStW Pr par D gate Y0 R0 i).1).st.k = 1 + i := by
      rw [gpassZ_k, hk i, Nat.add_comm]
    unfold hardB boxB at h1
    rw [hk'] at h1
    unfold PX.FH.hardRule
    simp only [decide_eq_true_eq] at h1 ⊢
    exact h1
  have hA0 := PX.FH.run_adm par orc (fun i => (runStW Pr par D gate Y0 R0 i).2)
    (PX.FH.hardRule bp Pr ω o L 1) (fun i => by rw [← hlog i]; rfl)
    (fun i => (hinv i).2.2.1) hO hgt N
  have hf : (fun j => (PP.strongRegLog (par.cfg j) (orc j) (runStW Pr par D gate Y0 R0 j).2).2) =
      (fun i => (regLogG Pr par gate (gpassZ Pr) (runStW Pr par D gate Y0 R0 i).1
        (runStW Pr par D gate Y0 R0 i).2).2) := by
    funext j
    rw [hlog j]
  have hH : hA bp P par n ω o plus D N = PX.FH.runHist Pr par D gate Y0 R0 N :=
    I1FHBridge.runHist_FH Pr par D gate Y0 R0 N
  have hA1 : PX.FH.Adm (PX.FH.FPar.ofReg par) (fun j => (orc j).guard) (PX.FH.hardRule bp Pr ω o L 1)
      PX.FH.CC.empty (hA bp P par n ω o plus D N) := by
    rw [hH]
    have e0 : PX.FH.Reg.cc (runStW Pr par D gate Y0 R0 0).2 = PX.FH.CC.empty := by
      have h0 : ∀ R, (runStW Pr par D gate Y0 R 0).2 = R := fun _ => rfl
      rw [h0 R0, hR0]
      exact PX.FH.startReg_cc Pr n ω o L par
    rw [hf, e0] at hA0
    exact hA0
  refine hA1.congr_guard ?_
  intro r hr
  have hrN : r.k < N := I1OpRun.runHist_clock Pr par (gpassZ Pr) gate X N r hr
  set k := r.k with hkr
  have hw := wRunC_eq_runA (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' hNR k hrN.le
  obtain ⟨hY, hF, h1⟩ := ident_A (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε k hrN.le
  have hs := split_A (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' k hrN.le
  have hnr : I1JPass.NoRef (I1MRule.rW bp P par ω o ϑ).P (runA bp P par n ω o plus D ϑ N k).Y.st := by
    rw [hY]
    exact hNR k hrN
  have hp : wPassC par' (I1MRule.rW bp P par ω o ϑ) (runA bp P par n ω o plus D ϑ N k) =
      gpassZ Pr (runA bp P par n ω o plus D ϑ N k).Y := by
    unfold wPassC
    rw [I1WTAgree.compPrimT_eq _ hs, I1WPrim.compPrim_allOne _ h1, cpassC_rulePrim]
    exact I1JPass.gpassF_eq_of_noRef _ hnr
  show guardIv (gpassZ Pr (runStW Pr par D gate Y0 R0 k).1) (runStW Pr par D gate Y0 R0 k).2 r.B =
    guardIv (wPassC par' (I1MRule.rW bp P par ω o ϑ) (wRunC par' (I1MRule.rW bp P par ω o ϑ) D ω o
      (y0A bp P n ω o plus) I1Geom.reg0 (hA bp P par n ω o plus D N) k))
      (wRunC par' (I1MRule.rW bp P par ω o ϑ) D ω o (y0A bp P n ω o plus) I1Geom.reg0
        (hA bp P par n ω o plus D N) k).F r.B
  rw [hw, hp, hY, hF, I1OpStep.strip_gpassZ]
  rfl

end Main

end PX.GF
