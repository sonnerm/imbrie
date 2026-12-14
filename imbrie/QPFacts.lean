import imbrie.QPLadder
import imbrie.FCGenRun

/-! # QPFacts · package RUN: the run's invariants and the dichotomy

`RunFacts` (`wf`, `ocoh`) and `QPObs.Dichotomy` from `FC.rule_run_legalY_of` (the run `F.runAt` is
literally its `S`, `rfl`), `FC.legal_not_isLongY_of`, `PN.R_eq_lo'`, `PN.R_ne_zero_cases`.
Hypothesis: `FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K` (no further `bp` assumption: the FC
theorems take `bp` as a plain argument; here `bp = F.bp`). See `QP_RUN_log.md`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS

namespace QPFacts

variable {F : QPRun.RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}

/-- The invariant package of the run at step `j`, from `rule_run_legalY_of` (every unit sample, every
`L`; the plus label and diagonalisation are those of the family). -/
theorem run_inv (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) :
    GInv (F.Pr γ ω) ω 0 (F.runAt γ ω L j).1 ∧ RInv F.par (F.runAt γ ω L j).1 (F.runAt γ ω L j).2 ∧
      PP.WFReg F.par j (F.runAt γ ω L j).2 :=
  let H := (FC.rule_run_legalY_of h F.bp ω hω 0 (F.plus L) (F.D L)).1 j
  ⟨H.1.1.2.1, H.1.1.2.2.1, H.1.1.2.2.2.1⟩

/-- **`RunFacts`** (package RUN). -/
theorem runFacts (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) : QPLadder.RunFacts F γ where
  wf := fun L _ hω j => (run_inv h hω L j).2.2
  ocoh := fun L _ hω j =>(run_inv h hω L j).2.1.orig

/-- **The dichotomy** (package RUN, S-DICH). -/
theorem dichotomy (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) : QPObs.Dichotomy F γ where
  split := by
    intro L e ω hω
    obtain ⟨hu, hh, j, he⟩ := hω
    cases j with
    | zero => exact Or.inl (Or.inl ⟨hu, hh, he⟩)
    | succ j =>
      obtain ⟨i, hi, hR, hk⟩ := he
      have hX := (run_inv h hu L j).1.wf
      have hV : (F.Pr γ ω).Valid := PX.SH.withRq_valid F.bp h.valid
      have hs : i ∈ Weak.short (F.Pr γ ω) (F.runAt γ ω L j).1.st :=
        Finset.mem_filter.2 ⟨hi, FC.legal_not_isLongY_of h F.bp ω hu (F.plus L) (F.D L) j i⟩
      by_cases hc : Weak.Crowded (F.Pr γ ω) (F.runAt γ ω L j).1.st i
      · have hl : PX.PN.lo (F.Pr γ ω) (F.runAt γ ω L j).1.st i ≠ 0 := by
          rw [← PX.PN.R_eq_lo' hV hX hs hc]; exact hR
        exact Or.inl (Or.inr ⟨hu, hh, j, i, hi, hl, hk⟩)
      · rcases PX.PN.R_ne_zero_cases hV hX hs hR with hl | ⟨t, ht, hta, -⟩
        · exact Or.inl (Or.inr ⟨hu, hh, j, i, hi, hl, hk⟩)
        · exact Or.inr ⟨hu, hh, j, i, hi, hc, ⟨t, ht, hta⟩, hk⟩

end QPFacts
