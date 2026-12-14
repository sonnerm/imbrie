import imbrie.LLAStepStatements

/-! # Heisenberg conjugation of scalars

`exp_neg_mul_exp` and `heis_smul_one`: exponential conjugation fixes scalars. -/

open MBL NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ImbrieModel.LLAStep

open BoundedMBL (Interaction)

/-- Conjugation by `exp (-G) , exp G` fixes scalars. -/
theorem exp_neg_mul_exp {L : ℕ} (G : Op L) : exp (-G) * exp G = 1 := by
  have h := NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (x := -G) (y := G)
    (Commute.neg_left (Commute.refl G))
    (by rw [expSeries_radius_eq_top]; exact edist_lt_top ..)
    (by rw [expSeries_radius_eq_top]; exact edist_lt_top ..)
  rw [neg_add_cancel, exp_zero] at h
  exact h.symm

theorem heis_smul_one {L : ℕ} {κ : ℕ → Type} [∀ j, Fintype (κ j)]
    (A : (j : ℕ) → Interaction L (κ j)) (n : ℕ) (c : ℂ) :
    heis A n (c • (1 : Op L)) = c • (1 : Op L) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change heis A n (exp (-(A n).total) * (c • (1 : Op L)) * exp (A n).total) = _
    rw [mul_smul_comm, mul_one, smul_mul_assoc, exp_neg_mul_exp, ih]

end ImbrieModel.LLAStep
