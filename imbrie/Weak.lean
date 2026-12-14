import imbrie.Quasi
import imbrie.ext.relations.QLAIOMToWLAIOM

/-!
# The polynomial-tail approximate target for Imbrie's chain

`ImbrieModel.WAStatement` has the shape of `QAStatement` and concludes
`MBL.IsWLAIOMLocalized`: one frame per length, operator-norm error tending to
zero, and for every power `k` a polynomial law for the prefactor of the tail
weighted by `(r+1)^k`. It follows from `QAStatement`.

It is the full-volume statement in the locality class of the finite-lifetime
target `StretchedPolynomialStatement` (see `fables_opinion.md` §37): that
target gives, without limited level attraction, conservation at scale
`exp(-exp(a t))` with a `(1+r)^k` tail law in every volume; `WAStatement`
asks for an error tending to zero with the length at fixed coupling.
-/

noncomputable section
open MBL MeasureTheory

namespace ImbrieModel

/-- Approximate localization with polynomial tail weights at every power,
for small coupling under limited level attraction. -/
def WAStatement (P : DisorderLaw) : Prop :=
  ∀ ν C : ℝ, 0 < ν → ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, |γ| ≤ γ₀ →
    LLA P γ ν C → IsWLAIOMLocalized (law P) (hamiltonian γ)

/-- The class is not empty for this model: the chain at zero coupling. -/
theorem isWLAIOMLocalized_zero (P : DisorderLaw) :
    IsWLAIOMLocalized (law P) (hamiltonian 0) :=
  (isPLAIOMLocalized_zero P).isQLAIOMLocalized.isWLAIOMLocalized

theorem waStatement_of_qaStatement {P : DisorderLaw} (h : QAStatement P) : WAStatement P := by
  intro ν C hν
  obtain ⟨γ₀, hγ₀, run⟩ := h ν C hν
  exact ⟨γ₀, hγ₀, fun γ hγ lla => (run γ hγ lla).isWLAIOMLocalized⟩

end ImbrieModel
