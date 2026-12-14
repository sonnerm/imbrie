import imbrie.QAInsideExact
import imbrie.QAFrontier
import imbrie.QAInsideScale

/-! # Imbrie's chain under limited level attraction -/

set_option autoImplicit false
open ImbrieModel ImbrieModel.QCurrentExact

namespace QAInside

/-- The same coupling threshold works for every chain length. -/
theorem imbrie (P : DisorderLaw) (ν C : ℝ) (hν : 0 < ν) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, |γ| ≤ γ₀ →
      LLA P γ ν C → IsExactQLIOMLocalized (law P) (hamiltonian γ) :=
  localization P ν C hν

/-- Keep the transverse coefficient fixed and increase the strength of the
bounded diagonal fields and Ising bonds. LLA is in normalized energy units. -/
theorem large_disorder (P : DisorderLaw) (g ν C : ℝ) (hν : 0 < ν) :
    ∃ W₀ : ℝ, 0 < W₀ ∧ ∀ W : ℝ, W₀ ≤ W → LLA P (g / W) ν C →
      IsExactQLIOMLocalized (law P) (disorderHamiltonian W g) :=
  large_of_exact (localization P) g ν C hν

theorem qa (P : DisorderLaw) : QAStatement P :=
  QAFrontier.qa_of_exact (localization P)

end QAInside
