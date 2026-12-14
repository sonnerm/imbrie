import imbrie.I1NVGate
import imbrie.I1NVReg
import imbrie.I1OpRun
import imbrie.I1MRule
import imbrie.I1TCover
import imbrie.I1H5Rule

/-!
# I1NV · a birth of the rule's own run, and what the structural headlines say at it
(worker T10, round `i1c`; log `imbrie/I1NV_log.md`)

**The hole** (`state_of_proof.md` §7 item 4 (c); `FH_log.md` §6; `fables_opinion.md` §§293.3, 295): no run
of the rule with a birth existed in Lean; on every known sample the clauses of `I1H5Rule.w11c_ruleNoH5T`
and its siblings that quantify over cores (`Pc ∈ regIn x.F`) or births (`birthsAt (rH … N) j`) were empty.

**The run.** `I1MRule.rX bp SJ.PJ parP1 SJ.nJ ωh 0 plus D` (the rule's run from the prefix at the rule's
window `RT.withRq` and gate `RP.ruleGate`, the run of `I1WAgree.wRun_rule`), its history
`I1MRule.rH … N`, on the one-site hard sample `ωh = I1ZInvInst.ωhard` (`Γ_0 = 1`, `h = J = 0`), any plus
label, any `Diag`, any box constants `bp` with `τ_0 ≤ 1` (and `0 < τ_0` for the run theorems).

* `hyp_h`: every hypothesis of `wRun_rule` at `(PJ, ωhard)`: `SB.Hyp`, `Small`, `Compat`, `0 < ε`.
* **`birth_rule`** (`κ_B ≥ 1/2`): `birthsAt (rH … N) 0 = [([0,0], [-28,28], [-28,28])]` for every `N ≥ 1`;
  the register after step 0 has the core `([-28,28], 4, [-28,28])`, its cell, and no waiting object.
* **`core_rule`**: T8's corrected run (the paper's `𝔚`, `wRunPT`) at clock 1 along that history has
  `regIn = [([-28,28], 4, [-28,28])]`, `χ_B = 1`, `g_B = ε_J^{4κ_B}/2`.
* **`w11c_birth`**: `I1H5Rule.w11c_ruleNoH5T` at that core (clock 1): a Hermitian table on its guard, a
  block form with gaps above `g_B`, `χ_B = ϑ(gate sum)` — no longer about an empty set.
* **`raise_rule`** (`κ_B ≤ 1/4`): no birth at step 0, the log is one raise, and the waiting object
  `([0,0], ν = 6)` survives the pass and the step of PX clock 1.
* `nv_birth`: all of it at explicit constants (`bpB`: `τ_0 = 1/2 = nJ.τ0`, `κ_B = 3/4 < κ = 1`; `bpR`:
  `κ_B = 1/4`), `plus = 0`, the spectral `Diag`, `N = 1`, `ϑ = I1FInst.theta0`, `par' = I1FInst.par0`.

Why the birth is honest: the waiting object is the prefix's (the stage-1 residual `γX_0` of the letter
at a resonant hard site, `nz = true`), eligible at PX clock 1 (`|C| = 1`, `ν = a_0 = 4 = a`); the
candidate is the collar `[-28,28]`; the gate is the rule's (a hard site `|Γ_0| = 1 ≥ τ_0` in `Q_B = {0}`,
the two slice eigenvalues `±γ` are `2ε_J²` apart, above `r_{Q_B}ε_J^{4κ_B} = ε_J^{4κ_B}`); the birth matrix
`γX_0` is not diagonal, so its rotation is not the identity. Degenerate as `I1YNV.nv_hard` is: no field,
no bond, the prefix's words are zero by value. Paper: `i1z_legal_run.md` samples Z, M1 (at legal
constants the same mechanism raises until `ε^{κ_B a_k} < γτ_0`, here `B = 2` makes it pass at once).
-/

set_option autoImplicit false

noncomputable section
open PX PX.RS PX.RP PX.RP.NVP I1OpRun I1MRule I1NVReg I1NVGate I1TCover

namespace I1NV

section
variable (bp : BoxPar) (plus : MBL.Config 1) (D : Diag 1)

theorem hyp_h : SB.Hyp SJ.PJ parP1 SJ.nJ 1 ωh ∧ SJ.PJ.Small RunInst.θ0 ∧ SJ.PJ.Compat RunInst.K0 ∧
    0 < SJ.PJ.ε :=
  ⟨(SJ.legal_params ωh I1ZInvInst.ωhard_unit).1, (SJ.legal_params ωh I1ZInvInst.ωhard_unit).2.2.1,
    (SJ.legal_params ωh I1ZInvInst.ωhard_unit).2.2.2.1, SJ.εJ_pos⟩

theorem rX_zero : rX bp SJ.PJ parP1 SJ.nJ ωh 0 plus D 0 =
    (Y0 bp plus, SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1) := by
  show runStW (Pw bp) parP1 D (RP.ruleGate bp (Pw bp) ωh 0) (Y0 bp plus)
    (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1) 0 = _
  unfold runStW; rfl

theorem rX_one : (rX bp SJ.PJ parP1 SJ.nJ ωh 0 plus D 1).2 =
    RP.regG (Pw bp) parP1 (RP.ruleGate bp (Pw bp) ωh 0) (gpassZ (Pw bp)) (Y0 bp plus)
      (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1) := by
  show (runStW (Pw bp) parP1 D (RP.ruleGate bp (Pw bp) ωh 0) (Y0 bp plus)
    (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1) (0 + 1)).2 = _
  unfold runStW
  rw [show runStW (Pw bp) parP1 D (RP.ruleGate bp (Pw bp) ωh 0) (Y0 bp plus)
    (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1) 0 = (Y0 bp plus, SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1) from
      rX_zero bp plus D]

theorem births_zero (N : ℕ) (hN : 0 < N) : birthsAt (rH bp SJ.PJ parP1 SJ.nJ ωh 0 plus D N) 0 =
    RP.bsG (Pw bp) parP1 (RP.ruleGate bp (Pw bp) ωh 0) (gpassZ (Pw bp)) (Y0 bp plus)
      (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1) := by
  rw [birthsAt_runHist _ _ _ _ _ N 0 hN]
  show RP.bsG (Pw bp) parP1 (RP.ruleGate bp (Pw bp) ωh 0) (gpassZ (Pw bp))
    (rX bp SJ.PJ parP1 SJ.nJ ωh 0 plus D 0).1 (rX bp SJ.PJ parP1 SJ.nJ ωh 0 plus D 0).2 = _
  rw [rX_zero]

theorem birth_rule (hτ1 : bp.τ0 ≤ 1) (hκ : 1 / 2 ≤ bp.κB) (N : ℕ) (hN : 0 < N) :
    birthsAt (rH bp SJ.PJ parP1 SJ.nJ ωh 0 plus D N) 0 = [(I00, B28, B28)] ∧
      (rX bp SJ.PJ parP1 SJ.nJ ωh 0 plus D 1).2.waiting = [] ∧
      (rX bp SJ.PJ parP1 SJ.nJ ωh 0 plus D 1).2.cores = [⟨B28, 4, B28⟩] ∧
      (rX bp SJ.PJ parP1 SJ.nJ ωh 0 plus D 1).2.cells = [B28] := by
  obtain ⟨h1, h2, h3, h4⟩ := step_birth bp plus hτ1 hκ
  rw [births_zero bp plus D N hN, rX_one]
  exact ⟨h1, h2, h3, h4⟩

end


section W
variable (bp : BoxPar) (plus : MBL.Config 1) (D : Diag 1) (N : ℕ) (ϑ : ℝ → ℝ)
  (par' : I1FRun.Params)

/-- The corrected completed run (the paper's `𝔚`, T8's `wRunPT`) at the rule's own history on `ωhard`. -/
abbrev xT (j : ℕ) : I1WRun.WSt 1 :=
  I1WTRun.wRunPT par' (rW bp SJ.PJ parP1 ωh 0 ϑ) D SJ.nJ (SB.mask SJ.nJ ωh) ωh 0 plus
    (rH bp SJ.PJ parP1 SJ.nJ ωh 0 plus D N) j

theorem xT_one (hτ : 0 < bp.τ0) (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1) (hN : 1 ≤ N) :
    (xT bp plus D N ϑ par' 1).F = I1OpStep.cc (rX bp SJ.PJ parP1 SJ.nJ ωh 0 plus D 1).2 ∧
      I1WAgree.AllOneSt (xT bp plus D N ϑ par' 1) := by
  obtain ⟨h1, h2⟩ := I1WTRule.wRunT_rule' bp (o := 0) plus D RunInst.θ0 RunInst.K0 (hyp_h).1 (hyp_h).2.1
    (hyp_h).2.2.1 N ϑ hϑ hτ (hyp_h).2.2.2 par' 1 hN
  exact ⟨(congrArg Prod.snd h1).symm, h2⟩

theorem gt_xT (hN : 0 < N) (hτ1 : bp.τ0 ≤ 1) (hκ : 1 / 2 ≤ bp.κB) :
    ((xT bp plus D N ϑ par' 1).gt B28).2 = SJ.εJ ^ (bp.κB * 4) / 2 := by
  have hb := (birth_rule bp plus D hτ1 hκ N hN).1
  show (I1WRun.setGates (rW bp SJ.PJ parP1 ωh 0 ϑ) ωh 0
    (I1WTRun.wPassT par' (rW bp SJ.PJ parP1 ωh 0 ϑ) (xT bp plus D N ϑ par' 0)) (xT bp plus D N ϑ par' 0).gt
    (birthsAt (rH bp SJ.PJ parP1 SJ.nJ ωh 0 plus D N) 0) B28).2 = _
  rw [hb]
  show (Function.update (xT bp plus D N ϑ par' 0).gt B28 (I1WRun.birthGate (rW bp SJ.PJ parP1 ωh 0 ϑ) ωh 0
    (I1WTRun.wPassT par' (rW bp SJ.PJ parP1 ωh 0 ϑ) (xT bp plus D N ϑ par' 0)) (I00, B28, B28)) B28).2 = _
  rw [Function.update_self]
  show RP.rad ωh (I1WRun.boxS bp (Pw bp) 0 1 _ B28) * (Pw bp).ε ^ (bp.κB * (Pw bp).a 1) / 2 = _
  unfold I1WRun.boxS
  rw [boxOf_h B28 _ (by decide), rad_h, one_mul, ε_Pw]
  congr 3

/-- **The corrected run at clock 1 has the new core**: its register's cores are `[([-28,28], 4, [-28,28])]`,
the core meets `Λ` (`regIn`), its stored gate is `χ_B = 1`, and `g_B = ε_J^{4κ_B}/2`
(`r_{Q_B} = 1`, `a_1 = 4`). -/
theorem core_rule (hτ : 0 < bp.τ0) (hτ1 : bp.τ0 ≤ 1) (hκ : 1 / 2 ≤ bp.κB)
    (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1) (hN : 1 ≤ N) :
    (xT bp plus D N ϑ par' 1).F.cores = [⟨B28, 4, B28⟩] ∧
      regIn (L := 1) (xT bp plus D N ϑ par' 1).F = [⟨B28, 4, B28⟩] ∧
      ((xT bp plus D N ϑ par' 1).gt B28).1 = 1 ∧
      ((xT bp plus D N ϑ par' 1).gt B28).2 = SJ.εJ ^ (bp.κB * 4) / 2 := by
  obtain ⟨hF, h1⟩ := xT_one bp plus D N ϑ par' hτ hϑ hN
  have hc : (xT bp plus D N ϑ par' 1).F.cores = [⟨B28, 4, B28⟩] := by
    rw [hF, I1OpStep.cc_cores]; exact (birth_rule bp plus D hτ1 hκ N hN).2.2.1
  refine ⟨hc, ?_, ?_, gt_xT bp plus D N ϑ par' hN hτ1 hκ⟩
  · have hne : decide (clip 1 B28).Nonempty = true := decide_eq_true ⟨0, clip_B28 0⟩
    unfold regIn
    rw [hc]
    simp [hne]
  · refine h1 (clip 1 B28, ((xT bp plus D N ϑ par' 1).gt B28).1) ?_
    unfold I1WPrim.coreUnits
    rw [hc]
    exact List.mem_singleton_self _

/-- **W11 (c) at the core born on the rule's own run** (T8's corrected run, clock 1, `w11c_ruleNoH5T`
applied to the core `([-28,28], 4, [-28,28])`): the table is Hermitian, supported on the guard, has a
block form whose gaps exceed `g_B` (its gate `χ_B = 1 ≠ 0`), and `χ_B = ϑ(gate sum)` for every block
form. Hypotheses: those of `wRun_rule` (all proved at `PJ`, `ωhard`) and the ranges of `τ_0`, `κ_B`. -/
theorem w11c_birth (hτ : 0 < bp.τ0) (hτ1 : bp.τ0 ≤ 1) (hκ : 1 / 2 ≤ bp.κB)
    (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1) (hϑ' : par'.ϑ = ϑ) (hN : 1 ≤ N) :
    let x := xT bp plus D N ϑ par' 1
    let Pc : PP.Core := ⟨B28, 4, B28⟩
    (tabSum x.Y.st (clip 1 Pc.iv)).IsHermitian ∧ I1FTens.Loc (clip 1 Pc.guard) (tabSum x.Y.st (clip 1 Pc.iv)) ∧
      (∀ i : Fin 1, (∀ Pc' ∈ x.F.cores, i ∉ clip 1 Pc'.iv) →
        Commute (tabSum x.Y.st (clip 1 Pc.iv)) (I1FTens.Zs i)) ∧
      (∀ Pc' ∈ regIn (L := 1) x.F, clip 1 Pc'.iv ⊆ clip 1 Pc.guard \ clip 1 Pc.iv →
        Commute (tabSum x.Y.st (clip 1 Pc.iv)) (tabSum x.Y.st (clip 1 Pc'.iv)) ∧
        ((x.gt Pc'.iv).1 = 0 → I1FTens.Loc (clip 1 Pc'.iv)ᶜ (tabSum x.Y.st (clip 1 Pc.iv)))) ∧
      (∃ bf : I1FRun.BlockForm (clip 1 Pc.iv) (clip 1 Pc.guard \ clip 1 Pc.iv)
          (tabSum x.Y.st (clip 1 Pc.iv)),
        (∀ y, I1TRun.BicommW x.Y x.F x.gt (clip 1 Pc.guard \ clip 1 Pc.iv) (bf.E y)) ∧
        ((x.gt Pc.iv).1 ≠ 0 → ∀ y a a', a ≠ a' → (x.gt Pc.iv).2 < |bf.lam y a - bf.lam y a'|)) ∧
      (∀ bf : I1FRun.BlockForm (clip 1 Pc.iv) (clip 1 Pc.guard \ clip 1 Pc.iv)
          (tabSum x.Y.st (clip 1 Pc.iv)),
        (x.gt Pc.iv).1 = par'.ϑ (I1Gate.gateSum (I1FRun.pGate (clip 1 Pc.iv) (clip 1 Pc.guard \ clip 1 Pc.iv))
          (x.gt Pc.iv).2 bf.lam)) := by
  have hPc : (⟨B28, 4, B28⟩ : PP.Core) ∈ regIn (L := 1) (xT bp plus D N ϑ par' 1).F := by
    rw [(core_rule bp plus D N ϑ par' hτ hτ1 hκ hϑ hN).2.1]
    exact List.mem_singleton_self _
  exact I1H5Rule.w11c_ruleNoH5T bp (o := 0) plus D RunInst.θ0 RunInst.K0 (hyp_h).1 (hyp_h).2.1
    (hyp_h).2.2.1 N ϑ hϑ hτ (hyp_h).2.2.2 par' hϑ' 1 hN hPc

end W

/-! ## The raise -/

/-- **A raise on the rule's own run** (`κ_B ≤ 1/4`): step 0 commits nothing, its log is the raise of
`[0,0]`, and the register after it keeps the waiting object `([0,0], ν = a_1 = 6)`: a waiting object
that survives the pass and the step of PX clock 1. -/
theorem raise_rule (bp : BoxPar) (plus : MBL.Config 1) (D : Diag 1) (hκ : bp.κB ≤ 1 / 4) (N : ℕ)
    (hN : 0 < N) :
    birthsAt (rH bp SJ.PJ parP1 SJ.nJ ωh 0 plus D N) 0 = [] ∧
      (RP.regLogG (Pw bp) parP1 (RP.ruleGate bp (Pw bp) ωh 0) (gpassZ (Pw bp)) (Y0 bp plus)
        (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1)).2 = [PP.Event.raise I00] ∧
      (rX bp SJ.PJ parP1 SJ.nJ ωh 0 plus D 1).2.waiting = [⟨I00, 6⟩] ∧
      (rX bp SJ.PJ parP1 SJ.nJ ωh 0 plus D 1).2.cores = [] := by
  obtain ⟨h1, h2, h3, h4⟩ := step_raise bp plus hκ
  rw [births_zero bp plus D N hN, rX_one]
  exact ⟨h1, h2, h3, h4⟩

/-! ## Instances -/

/-- Box constants with the gate's mask level equal to the prefix's (`τ_0 = nJ.τ0 = 1/2`) and
`κ_B = 3/4 < κ = 1`. -/
def bpB : BoxPar := ⟨1, 1, 1 / 2, 3 / 4, 1⟩
/-- The same with `κ_B = 1/4`. -/
def bpR : BoxPar := ⟨1, 1, 1 / 2, 1 / 4, 1⟩

/-- **Non-vacuity**: the birth, the core with `χ_B = 1`, W11 (c) at it (at `bpB`, `plus = 0`, the
spectral `Diag`, `N = 1`, `ϑ = I1FInst.theta0`, `par' = I1FInst.par0`), and the raise (at `bpR`). -/
theorem nv_birth :
    birthsAt (rH bpB SJ.PJ parP1 SJ.nJ ωh 0 0 (Diag.spectral 1) 1) 0 = [(I00, B28, B28)] ∧
      regIn (L := 1) (xT bpB 0 (Diag.spectral 1) 1 I1FInst.theta0 I1FInst.par0 1).F = [⟨B28, 4, B28⟩] ∧
      ((xT bpB 0 (Diag.spectral 1) 1 I1FInst.theta0 I1FInst.par0 1).gt B28).1 = 1 ∧
      birthsAt (rH bpR SJ.PJ parP1 SJ.nJ ωh 0 0 (Diag.spectral 1) 1) 0 = [] ∧
      (rX bpR SJ.PJ parP1 SJ.nJ ωh 0 0 (Diag.spectral 1) 1).2.waiting = [⟨I00, 6⟩] := by
  have hτ : (0 : ℝ) < bpB.τ0 := by norm_num [bpB]
  have hτ1 : bpB.τ0 ≤ 1 := by norm_num [bpB]
  have hκ : (1 : ℝ) / 2 ≤ bpB.κB := by norm_num [bpB]
  have hκR : bpR.κB ≤ 1 / 4 := by norm_num [bpR]
  have hc := core_rule bpB 0 (Diag.spectral 1) 1 I1FInst.theta0 I1FInst.par0 hτ hτ1 hκ
    I1FInst.par0.ϑ_one le_rfl
  exact ⟨(birth_rule bpB 0 (Diag.spectral 1) hτ1 hκ 1 one_pos).1, hc.2.1, hc.2.2.1,
    (raise_rule bpR 0 (Diag.spectral 1) hκR 1 one_pos).1, (raise_rule bpR 0 (Diag.spectral 1) hκR 1 one_pos).2.2.1⟩

example := w11c_birth bpB 0 (Diag.spectral 1) 1 I1FInst.theta0 I1FInst.par0 (by norm_num [bpB])
  (by norm_num [bpB]) (by norm_num [bpB]) I1FInst.par0.ϑ_one rfl le_rfl

end I1NV
