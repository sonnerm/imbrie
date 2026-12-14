import imbrie.FHTier1
import imbrie.FHTier2Aux
import imbrie.RPZero
import imbrie.SBDefs

/-! # FH · tier 2: the frozen statements (`FH_workorder.md` items T2-1, T2-2)

`formal_run.md` §3.2 (Lemma R), §11 L2. Statements frozen; proved here:
`startReg_cc`, `hardRule`, `runHist`, T2-1, T2-2 (helpers in `FHTier2Aux`). No `sorry`.

* **T2-1** `opStep_strip`: `opStep` does not read the register part of its input.
* **T2-2** `lemmaR`: **Lemma R as an identity of recursions**: if the rule's step is the step taken
  (gated) at every step before `j`, the state of the rule's (ZN) run at step `j`, stripped, is the
  formal run `opRun` driven by the run's own history, from the stripped start and the start's
  `(cells, cores)`. No (NR) hypothesis: the formal run uses the same pass `gpassZ`, refusal branch
  included (`FH_log.md` §3).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.FH

open ImbrieModel PX.PW PX.RS PX.RP PX.SB

section Defs
variable {L : ℕ} (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)
  (Y0 : GState L) (R0 : PP.Reg)

/-- **The history of the rule's (ZN) run** from `(Y0, R0)`, clocks `0, …, n − 1` (rule clock `j` =
step `j` = PX clock `Y0.st.k + j`). -/
def runHist (n : ℕ) : Hist :=
  histOf (fun i => (regLogG P par gate (gpassZ P) (runStW P par D gate Y0 R0 i).1
    (runStW P par D gate Y0 R0 i).2).2) n

end Defs

/-- **The mask oracle**: G5's mask clause (`RP.hardB`) as a function of the rule clock `j` and the
guard `S` (PX clock `k0 + j`): `Q_B ∩ Λ` contains a site with `|Γ_x| ≥ τ_0`. -/
def hardRule (bp : BoxPar) (P : Params) (ω : Disorder) (o : ℤ) (L k0 : ℕ) (j : ℕ) (S : PP.Iv) :
    Bool :=
  decide (∃ x ∈ (boxOf o L S (bp.Kcmp * P.a (k0 + j) +
      (reach bp P (k0 + j) + bp.Cinv * P.a (k0 + j) + 3))).sites, bp.τ0 ≤ |transverse ω x|)

/-- The prefix's register has no cell and no core (`RS.first_clock` and T1-1). -/
theorem startReg_cc (P : Params) (n : Birth.Stage.Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)
    (par : PP.RegParams) : Reg.cc (startReg P n ω o L par) = CC.empty := by
  unfold startReg
  rw [strongRegLog_cc]
  have h : birthsOf (PP.strongRegLog (cfg par 0) (SB.oracle P n ω o L) emptyReg).2 = [] :=
    (first_clock par _).2
  rw [h]
  rfl

section Thms
variable {L : ℕ} (P : Params) (par : PP.RegParams) (D : Diag L)

/-- **T2-1. `opStep` does not read the register part of its input.** -/
theorem opStep_strip (bs : List (PP.Iv × PP.Iv × PP.Iv)) (x : CC) (Y : GState L) :
    opStep P D bs x (stripW Y) = opStep P D bs x Y := by
  unfold opStep
  rw [gpassZ_strip]
  exact opData_strip_geo P D bs x _ (gpassZ P Y)

/-- **T2-2. Lemma R** (`formal_run.md` 3.2; §11 L2 "`Run ω = OpRun (H ω) (μ ω) ω`"). -/
theorem lemmaR (gate : GateRule L) (Y0 : GState L) (R0 : PP.Reg) (j : ℕ)
    (hg : ∀ i < j, IsGated P (ruleDataG P par D gate (gpassZ P) (runStW P par D gate Y0 R0 i).1
      (runStW P par D gate Y0 R0 i).2)) :
    stripW (runStW P par D gate Y0 R0 j).1 =
      opRun P D (fun i => par.a (Y0.st.k + i)) (stripW Y0) (Reg.cc R0)
        (runHist P par D gate Y0 R0 j) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih' := ih (fun i hi => hg i (by omega))
    have hgj := hg j (by omega)
    -- the register identity along the run
    have hrc := run_cc (fun i => PX.RS.cfg par (runStW P par D gate Y0 R0 i).1.st.k)
      (fun i => oracleG P gate (gpassZ P) (runStW P par D gate Y0 R0 i).1
        (runStW P par D gate Y0 R0 i).2)
      (fun i => (runStW P par D gate Y0 R0 i).2) (fun i => rfl) (j + 1)
    have ha : (fun i => (PX.RS.cfg par (runStW P par D gate Y0 R0 i).1.st.k).a) =
        fun i => par.a (Y0.st.k + i) := by
      funext i
      show par.a (runStW P par D gate Y0 R0 i).1.st.k = _
      rw [runStW_clock]
    rw [ha] at hrc
    have hcc : Reg.cc (regG P par gate (gpassZ P) (runStW P par D gate Y0 R0 j).1
        (runStW P par D gate Y0 R0 j).2) =
        fRegFrom (fun i => par.a (Y0.st.k + i)) (Reg.cc R0) (runHist P par D gate Y0 R0 (j + 1))
          (j + 1) := hrc
    have hbs : bsG P par gate (gpassZ P) (runStW P par D gate Y0 R0 j).1
        (runStW P par D gate Y0 R0 j).2 = (runHist P par D gate Y0 R0 (j + 1)).trips j :=
      (histOf_trips (fun i => (regLogG P par gate (gpassZ P) (runStW P par D gate Y0 R0 i).1
        (runStW P par D gate Y0 R0 i).2).2) j).symm
    have hH : ∀ t ≤ j, (runHist P par D gate Y0 R0 (j + 1)).before t =
        (runHist P par D gate Y0 R0 j).before t := fun t ht => histOf_before_succ _ j t ht
    show stripW (safeDataZ P par D gate (runStW P par D gate Y0 R0 j).1
        (runStW P par D gate Y0 R0 j).2).out =
      opStep P D ((runHist P par D gate Y0 R0 (j + 1)).trips j)
        (fRegFrom (fun i => par.a (Y0.st.k + i)) (Reg.cc R0) (runHist P par D gate Y0 R0 (j + 1))
          (j + 1))
        (opRun P D (fun i => par.a (Y0.st.k + i)) (stripW Y0) (Reg.cc R0)
          (runHist P par D gate Y0 R0 (j + 1)) j)
    rw [opRun_congr P D _ _ _ _ _ j hH, ← ih', ← hcc, ← hbs, opStep_strip,
      safeDataZ_eq P par D gate _ _ hgj]
    exact factor P par D gate _ _

end Thms

end PX.FH
