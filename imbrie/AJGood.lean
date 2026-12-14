import imbrie.Model

noncomputable section
namespace ImbrieModel.AJGood

/-- All three disorder streams lie in the unit box. -/
def UnitBox (ω : Disorder) : Prop :=
  (∀ z, |transverse ω z| ≤ 1) ∧ (∀ x, |field ω x| ≤ 1) ∧ (∀ x, |bond ω x| ≤ 1)

end ImbrieModel.AJGood
