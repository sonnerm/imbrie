import imbrie.ext.anderson.Fock

/-! Probability space and exact goal for the Anderson model in Anderson.tex. -/

noncomputable section
open MeasureTheory MBL
open scoped ENNReal NNReal
namespace Anderson

/-- The one-site law has a bounded compactly supported Lebesgue density. -/
def HasBoundedCompactDensity (ν : Measure ℝ) : Prop :=
  ∃ ρ : ℝ → ℝ≥0, Measurable ρ ∧ HasCompactSupport ρ ∧
    (∃ B, ∀ x, ρ x ≤ B) ∧ ν = volume.withDensity (fun x => (ρ x : ℝ≥0∞))

abbrev Disorder := ℕ → ℝ

def disorderLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] : Measure Disorder :=
  Measure.infinitePi (fun _ : ℕ => ν)

instance (ν : Measure ℝ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (disorderLaw ν) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => ν)))

theorem siteLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : ℕ) :
    (disorderLaw ν).map (fun ω => ω i) = ν :=
  Measure.infinitePi_map_eval _ _

def spinFamily : (L : ℕ) → Disorder → Op L :=
  hamiltonian (fun i ω => ω i)

def spinDressing (L : ℕ) (ω : Disorder) : Matrix.unitaryGroup (Config L) ℂ :=
  dressing (fun i => ω i.val)

/-- The model-specific statement being formalized. Its hypotheses concern only
the single-site distribution, and the hopping amplitude in spinFamily is one. -/
def AndersonLocalizedStatement : Prop :=
  ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], HasBoundedCompactDensity ν →
    IsLIOMLocalized (disorderLaw ν) spinFamily

end Anderson
