import imbrie.ext.anderson.weak_box.WeakBox
import imbrie.ext.anderson.Dynamical
import imbrie.ext.relations.LIOMToPLIOM

/-! Spin-chain localization for the open unit-hopping Anderson model with
independent uniform site potentials on `[-W,W]`. -/

open MeasureTheory MBL
namespace Anderson

/-- Ensemble LIOM at every positive disorder half-width. -/
theorem weakBox_liom (W : ℝ) (hW : 0 < W) :
    letI := isProbabilityMeasure_boxLaw hW
    IsLIOMLocalized (disorderLaw (boxLaw W)) spinFamily := by
  let := isProbabilityMeasure_boxLaw hW
  exact anderson_localized_of_dynamical_localization _ (weakBox_dynamicalLocalization W hW)

/-- Ensemble PLIOM at each prescribed stretching exponent, including one. -/
theorem weakBox_pliom (W : ℝ) (hW : 0 < W) (β : ℝ) (hβ : 0 < β) (hle : β ≤ 1) :
    letI := isProbabilityMeasure_boxLaw hW
    IsPLIOMLocalized (disorderLaw (boxLaw W)) spinFamily β := by
  let := isProbabilityMeasure_boxLaw hW
  exact (weakBox_liom W hW).pliom.of_le hβ hle

/-- ALIOM in the repository's ensemble definition. -/
theorem weakBox_aliom (W : ℝ) (hW : 0 < W) :
    letI := isProbabilityMeasure_boxLaw hW
    IsALIOMLocalized (disorderLaw (boxLaw W)) spinFamily := by
  let := isProbabilityMeasure_boxLaw hW
  exact (weakBox_liom W hW).aliom

/-- Sample LIOM and all prescribed PLIOM exponents on one event of probability one. -/
theorem weakBox_sample (W : ℝ) (hW : 0 < W) :
    letI := isProbabilityMeasure_boxLaw hW
    ∀ᵐ ω ∂disorderLaw (boxLaw W),
      IsLIOMLocalizedSample (fun L => spinFamily L ω) ∧
      ∀ β : ℝ, 0 < β → β ≤ 1 → IsPLIOMLocalizedSample (fun L => spinFamily L ω) β := by
  let := isProbabilityMeasure_boxLaw hW
  filter_upwards [anderson_sample_of_dynamical_localization _ (weakBox_dynamicalLocalization W hW)]
    with ω h
  exact ⟨h, fun _ hβ hle => h.pliom.of_le hβ hle⟩

end Anderson
