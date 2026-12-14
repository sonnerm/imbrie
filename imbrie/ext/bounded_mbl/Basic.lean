import imbrie.ext.bounded_mbl.Model
import imbrie.ext.properties.light_cone.Basic

/-!
# First facts about the bounded-disorder chain

* `BoundedMBL.isLIOMLocalized_zero`: without hopping the chain is diagonal, hence
  localized for every interaction `Δ` (with `U = 1`). This is the starting point of the
  expansion in `J` and shows that the conclusion of `BoundedMBL.Statement` holds at `J = 0`.
* `BoundedMBL.LLA.law_not_boxSep_le`: the one consequence of `LLA` used at a single scale:
  an interval of `n` sites has all levels `(2C)^{-n/ν}` apart except with probability
  `2^{-n}`.
-/

open MeasureTheory MBL Matrix
open scoped ENNReal

noncomputable section

namespace BoundedMBL

/-! ### No hopping -/

theorem commute_zz_siteOp {m : ℕ} (i j k : Fin m) : Commute (zz i j) (siteOp k (pauli 2)) := by
  unfold zz
  simp only [Anderson.siteOp_pauli_two]
  exact (Matrix.commute_diagonal _ _).mul_left (Matrix.commute_diagonal _ _)

theorem commute_site_siteOp {m : ℕ} (i k : Fin m) :
    Commute (siteOp i (pauli 2)) (siteOp k (pauli 2)) := by
  simp only [Anderson.siteOp_pauli_two]
  exact Matrix.commute_diagonal _ _

/-- Without hopping the Hamiltonian commutes with every `σ^z_k`. -/
theorem commute_chainHam_zero (Δ : ℝ) (m : ℕ) (h : ℕ → ℝ) (k : Fin m) :
    Commute (chainHam 0 Δ m h) (siteOp k (pauli 2)) := by
  unfold chainHam
  refine Commute.sum_left _ _ _ fun i _ => ?_
  refine Commute.add_left ((commute_site_siteOp i k).smul_left _) ?_
  by_cases hi : i.val + 1 < m
  · simp only [hi, ↓reduceDIte, Complex.ofReal_zero, zero_smul, zero_add]
    exact (commute_zz_siteOp _ _ k).smul_left _
  · simp only [hi, ↓reduceDIte]
    exact Commute.zero_left _

/-- Without hopping the chain is localized, for every interaction strength. -/
theorem isLIOMLocalized_zero (Δ : ℝ) : IsLIOMLocalized law (hamiltonian 0 Δ) :=
  ⟨{ ξ := 1, K := 0, α := 1, ξ_pos := one_pos, α_pos := one_pos
     U := fun _ _ => 1
     conserved := fun L => Filter.Eventually.of_forall fun ω i => by
      have h : lbit (1 : Matrix.unitaryGroup (Config L) ℂ) i 2 = siteOp i (pauli 2) := by
        simp [lbit]
      rw [h]
      exact commute_chainHam_zero Δ L ω i
     tail_bound := by
      intro L i M hM
      refine le_trans (measure_mono (t := ∅) ?_) (by simp)
      rintro ω ⟨a, r, hlt⟩
      rw [tail_one, mul_zero] at hlt
      exact absurd hlt (not_lt.mpr hM.le) }⟩

/-! ### The gap at one scale -/

/-- Under `LLA(ν, C)` an interval of `n` sites has all its levels `(2C)^{-n/ν}` apart,
except with probability `2^{-n}`. -/
theorem LLA.law_not_boxSep_le {J Δ ν C : ℝ} (h : LLA J Δ ν C) (hν : 0 < ν) (hC : 0 < C)
    (o n : ℕ) :
    law {ω | ¬ BoxSep J Δ ω o n ((2 * C) ^ (-(n : ℝ) / ν))} ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
  have h2C : (0 : ℝ) < 2 * C := by positivity
  refine (h o n _ (Real.rpow_pos_of_pos h2C _)).trans (le_of_eq ?_)
  congr 1
  rw [← Real.rpow_mul h2C.le, div_mul_cancel₀ _ hν.ne', Real.rpow_neg h2C.le,
    Real.rpow_natCast, mul_pow, one_div, inv_pow]
  field_simp

end BoundedMBL
