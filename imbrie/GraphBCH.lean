import imbrie.ext.bounded_mbl.LocalConjugation

/-! # The BCH series after eliminating the accepted perturbation -/

open MBL Matrix NormedSpace BoundedMBL.Interaction
open scoped Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale

/-- When the homological equation cancels the accepted perturbation, only
positive commutator orders contribute to the correction. The index `n`
represents commutator order `n + 1`. -/
theorem graph_bch_hasSum {L : ℕ} (S D P R : Op L) (cancel : ad S D = -P) :
    HasSum
      (fun n : ℕ =>
        (((n + 1 : ℕ) : ℂ) / ((n + 2).factorial : ℂ)) • ((ad S ^ (n + 1)) P) +
        (((n + 1).factorial : ℂ)⁻¹) • ((ad S ^ (n + 1)) R))
      (exp S * (D + P + R) * exp (-S) - (D + R)) := by
  let f := ad S
  have shift (n : ℕ) : (f ^ (n + 1)) D = -(f ^ n) P := by
    rw [pow_succ]
    change (f ^ n) (f D) = _
    rw [cancel, map_neg]
  have diagonal := (hasSum_nat_add_iff' 2).mpr (hasSum_ad S D)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero,
    one_apply_eq_self, zero_add, pow_one, cancel] at diagonal
  have accepted := (hasSum_nat_add_iff' 1).mpr (hasSum_ad S P)
  have remaining := (hasSum_nat_add_iff' 1).mpr (hasSum_ad S R)
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_smul, pow_zero, one_apply_eq_self] at accepted remaining
  have combined := (diagonal.add accepted).add remaining
  rw [show exp S * D * exp (-S) - (D + -P) +
      (exp S * P * exp (-S) - P) + (exp S * R * exp (-S) - R) =
      exp S * (D + P + R) * exp (-S) - (D + R) by
        simp only [mul_add, add_mul]
        abel] at combined
  apply combined.congr_fun
  intro n
  change _ = ((n + 2).factorial : ℂ)⁻¹ • ((f ^ (n + 2)) D) +
      ((n + 1).factorial : ℂ)⁻¹ • ((f ^ (n + 1)) P) +
      ((n + 1).factorial : ℂ)⁻¹ • ((f ^ (n + 1)) R)
  rw [show n + 2 = (n + 1) + 1 by rfl, shift]
  have coefficient : ((n + 1).factorial : ℂ)⁻¹ - ((n + 2).factorial : ℂ)⁻¹ =
      ((n + 1 : ℕ) : ℂ) / ((n + 2).factorial : ℂ) := by
    rw [show (n + 2).factorial = (n + 2) * (n + 1).factorial from Nat.factorial_succ (n + 1)]
    push_cast
    have hn : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
    have hf : ((n + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero (n + 1))
    field_simp
    ring
  rw [← coefficient, sub_smul, smul_neg]
  abel

end ImbrieModel.Multiscale
