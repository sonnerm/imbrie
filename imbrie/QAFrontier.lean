import imbrie.QCurrentExact

/-!
# From exact to approximate small-coupling localization
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel ImbrieModel.QCurrentExact

namespace QAFrontier

/-- Forgetting exactness recovers the original QA target with zero error. -/
theorem qa_of_exact {P : DisorderLaw} (h : ExactQStatement P) : ImbrieModel.QAStatement P := by
  intro ν C hν
  obtain ⟨γ₀, hp, hs⟩ := h ν C hν
  refine ⟨γ₀, hp, fun γ hγ hl => ?_⟩
  obtain ⟨w⟩ := hs γ hγ hl
  exact ⟨w.toApproximate⟩

end QAFrontier
