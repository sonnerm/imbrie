import imbrie.LLAStepStatements

/-! # Locality and skewness lemmas for restricted Heisenberg conjugations

Proved: `supportedOnExp`, `supportedOn_neg`, `supportedOnHeisRestrict`, `restrictSkew`. -/

open MBL MFI

noncomputable section

namespace ImbrieModel.LLAStep

open BoundedMBL (Interaction)
open ImbrieModel.IntervalAverage (restrictTo SupportedOn.mul' supportedOn_total_restrictTo)

/-- An operator supported on `S` has its exponential supported on `S`. -/
theorem supportedOnExp : SupportedOnExp := by
  intro L S A hA j hj P
  exact (hA j hj P).exp_right

theorem supportedOn_neg {L : ℕ} {S : Finset (Fin L)} {A : Op L} (hA : SupportedOn S A) :
    SupportedOn S (-A) :=
  fun j hj P => (hA j hj P).neg_right

theorem supportedOnHeisRestrict : SupportedOnHeisRestrict := by
  intro L κ _ A n Y
  induction n with
  | zero => intro O hO; exact hO
  | succ n ih =>
    intro O hO
    have hT : SupportedOn Y (restrictTo (A n) Y).total := supportedOn_total_restrictTo _ _
    have h1 := supportedOnExp L Y _ (supportedOn_neg hT)
    have h2 := supportedOnExp L Y _ hT
    exact ih _ (SupportedOn.mul' (SupportedOn.mul' h1 hO) h2)

theorem restrictSkew : RestrictSkew := by
  intro L ι _ A Y h
  unfold Interaction.total
  rw [star_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : A.region x ⊆ Y
  · simp only [restrictTo, hx, ↓reduceIte]
    exact h x
  · simp only [restrictTo, hx, ↓reduceIte, star_zero, neg_zero]

end ImbrieModel.LLAStep
