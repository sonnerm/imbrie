import imbrie.I1FHBridge
import imbrie.I1JPass
import imbrie.I1OpStep
import imbrie.I1OpRun

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.FC

open PX PX.PW PX.RS I1OpStep I1OpRun

variable {L : ℕ}

/-- `opStep` with the pass `gpassF` is `I1JPass.opStepF` after `stripW`. -/
theorem opStep_F (P : PX.Params) (D : Diag L) (c : PP.StepCfg) (Y : GState L) (F : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) :
    FH.stripW (opStep P D c (I1JPass.gpassF P Y) F bs).1 =
      I1JPass.opStepF P D bs (FH.Reg.cc (commitBs c F bs)) Y := by
  show FH.stripW (stepData P D (I1JPass.gpassF P Y) (cc (commitBs c F bs)) bs).out =
    FH.stripW (FH.opData P D (I1JPass.gpassF P Y) bs (FH.Reg.cc (commitBs c F bs))
      (FH.Reg.cc (commitBs c F bs)).toReg).out
  rw [I1FHBridge.stepData_FH]
  exact FH.strip_opData P D _ _ _ _ _

theorem gpassF_strip (P : PX.Params) (Y : GState L) :
    I1JPass.gpassF P (FH.stripW Y) = FH.stripW (I1JPass.gpassF P Y) := by
  unfold I1JPass.gpassF I1JPass.cpass FH.stripW
  refine FH.gstate_eq ?_ ?_
  · dsimp only [I1JPass.passGeo, FH.stripGeo]
    congr 1 <;> (funext o; rcases o with o | i <;> rfl)
  · refine heq_of_eq ?_
    funext q
    rcases q with q | z
    · rcases q with q | i | w | w <;> rfl
    · rfl

theorem opStepF_strip (P : PX.Params) (D : Diag L) (bs : List (PP.Iv × PP.Iv × PP.Iv)) (x : FH.CC)
    (Y : GState L) :
    I1JPass.opStepF P D bs x (FH.stripW Y) = I1JPass.opStepF P D bs x Y := by
  unfold I1JPass.opStepF
  rw [gpassF_strip]
  exact FH.opData_strip_geo P D bs x _ (I1JPass.gpassF P Y)

theorem formalRun_F_aux (P : PX.Params) (par : PP.RegParams) (D : Diag L) (Y0 : GState L)
    (F0 : PP.Reg) (hk : Y0.st.k = 1) {H : I1Hist.Hist} (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) :
    ∀ j, FH.stripW (formalRun P par D (I1JPass.gpassF P) Y0 F0 H j).1 =
        I1JPass.opRunF P D (FH.FPar.ofReg par).a (FH.stripW Y0) (FH.Reg.cc F0) H j ∧
      FH.Reg.cc (formalRun P par D (I1JPass.gpassF P) Y0 F0 H j).2 =
        FH.fRegFrom (FH.FPar.ofReg par).a (FH.Reg.cc F0) H j := by
  intro j
  induction j with
  | zero =>
    refine ⟨rfl, ?_⟩
    have e : FH.Hist.before H 0 = [] := List.filter_eq_nil_iff.2 (fun r _ => by simp)
    show FH.Reg.cc F0 = FH.applyRecs _ _ (FH.Hist.before H 0)
    rw [e]
    rfl
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hclk : cfg par (formalRun P par D (I1JPass.gpassF P) Y0 F0 H j).1.st.k = par.cfg j := by
      rw [formalRun_clock P par D (I1JPass.gpassF P) (fun _ => rfl) Y0 F0 H j, hk]
      exact (congrArg (cfg par) (Nat.add_comm 1 j)).trans (cfg_succ par j)
    have hreg : FH.Reg.cc (commitBs (par.cfg j) (formalRun P par D (I1JPass.gpassF P) Y0 F0 H j).2
        (birthsAt H j)) = FH.fRegFrom (FH.FPar.ofReg par).a (FH.Reg.cc F0) H (j + 1) :=
      (I1OpStep.commitBs_FH (par.cfg j) (birthsAt H j) _).trans
        ((congrArg (fun x => FH.stepCC (par.cfg j).a x (birthsAt H j)) ih2).trans
          (I1FHBridge.fRegFrom_succ_FH (FH.FPar.ofReg par).a (FH.Reg.cc F0) hs j).symm)
    constructor
    · show FH.stripW (opStep P D (cfg par (formalRun P par D (I1JPass.gpassF P) Y0 F0 H j).1.st.k)
          (I1JPass.gpassF P (formalRun P par D (I1JPass.gpassF P) Y0 F0 H j).1)
          (formalRun P par D (I1JPass.gpassF P) Y0 F0 H j).2 (birthsAt H j)).1 =
        I1JPass.opStepF P D (H.trips j)
          (FH.fRegFrom (FH.FPar.ofReg par).a (FH.Reg.cc F0) H (j + 1))
          (I1JPass.opRunF P D (FH.FPar.ofReg par).a (FH.stripW Y0) (FH.Reg.cc F0) H j)
      rw [hclk, opStep_F, hreg, ← ih1, opStepF_strip, I1FHBridge.birthsAt_FH]
    · show FH.Reg.cc (cc (commitBs (cfg par (formalRun P par D (I1JPass.gpassF P) Y0 F0 H j).1.st.k)
          (formalRun P par D (I1JPass.gpassF P) Y0 F0 H j).2 (birthsAt H j))) =
        FH.fRegFrom (FH.FPar.ofReg par).a (FH.Reg.cc F0) H (j + 1)
      rw [hclk]
      exact hreg

end PX.FC
