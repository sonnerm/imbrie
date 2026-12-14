import imbrie.ext.anderson.DecaySum
import imbrie.ext.anderson.SpinLocality
import imbrie.ext.relations.EnsembleToSample

/-!
# The Anderson chain from one-particle dynamical localization

The only hypothesis left is the one-particle estimate of Anderson.tex,
eq. (input): the mean of `sup_t |(e^{-ith})_{xy}|` decays exponentially in
`|x - y|`, uniformly in the volume. Everything on the spin chain (exact
conservation, locality of the dressed Pauli operators, the probability bound)
is proved in Lean.
-/

open MBL MeasureTheory
noncomputable section
namespace Anderson

/-- Finite-volume one-particle dynamical localization for the site law `ν`,
uniformly in the length and in the two sites. -/
def DynamicalLocalization (ν : Measure ℝ) [IsProbabilityMeasure ν] : Prop :=
  ∃ A q : ℝ, 0 ≤ A ∧ 0 ≤ q ∧ q < 1 ∧ ∀ L (x y : Fin L),
    (∫ ω, timeSup (fun i : Fin L => ω i.val) x y ∂(disorderLaw ν)) ≤
      A * q ^ Nat.dist x.val y.val

/-- One-particle dynamical localization implies LIOM localization of the
ensemble of unit-hopping Anderson spin chains. -/
theorem anderson_localized_of_dynamical_localization (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : DynamicalLocalization ν) : IsLIOMLocalized (disorderLaw ν) spinFamily := by
  obtain ⟨A, q, hA, hq, hq', dyn⟩ := h
  exact anderson_localized_of_tail_le_crossSum ν hA hq hq' dyn
    (fun L ω i a r => tail_le_crossSum (fun j : Fin L => ω j.val) i a r)

/-- One-particle dynamical localization implies that almost every disorder
realization of the Anderson spin chain is sample localized. -/
theorem anderson_sample_of_dynamical_localization (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : DynamicalLocalization ν) :
    ∀ᵐ ω ∂(disorderLaw ν), IsLIOMLocalizedSample fun L => spinFamily L ω :=
  isLIOMLocalizedSample_ae (anderson_localized_of_dynamical_localization ν h)

end Anderson

end