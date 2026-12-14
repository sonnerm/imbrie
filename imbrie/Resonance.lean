import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Simultaneous first-order resonance windows (Imbrie §2.1)

The shifts may depend arbitrarily on the entire external sample. After fixing it,
each event restricts just one independent longitudinal field.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace ImbrieModel

/-- The four choices of neighboring spin signs, including both signs at an endpoint
as an overestimate under frozen boundary conditions. -/
abbrev Neighbors := Fin 2 × Fin 2

def flipWindow (ε shift : ℝ) : Set ℝ := {h | |2 * (h + shift)| < ε}

theorem flipWindow_eq (ε shift : ℝ) :
    flipWindow ε shift = Set.Ioo (-shift - ε/2) (-shift + ε/2) := by
  ext h
  change |2 * (h + shift)| < ε ↔ _ ∧ _
  rw [abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private theorem four_windows_le (μ : Measure ℝ) (ρ : ℝ≥0∞)
    (hμ : μ ≤ ρ • volume) (ε : ℝ) (b : Neighbors → ℝ) :
    μ (⋃ q, flipWindow ε (b q)) ≤ 4 * (ρ * ENNReal.ofReal ε) := by
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc
    ∑ q, μ (flipWindow ε (b q)) ≤ ∑ _q : Neighbors, ρ * ENNReal.ofReal ε := by
      apply Finset.sum_le_sum
      intro q _
      refine (hμ (flipWindow ε (b q))).trans_eq ?_
      rw [Measure.smul_apply, smul_eq_mul, flipWindow_eq, Real.volume_Ioo]
      ring_nf
    _ = _ := by simp [Neighbors, nsmul_eq_mul]

/-- Product bound before integrating out the other disorder. No independence between
shifts at different sites is needed. -/
theorem law_four_windows_le {Y : Type*} [MeasurableSpace Y]
    (μ : ℤ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (ρ : ℝ≥0∞) (hμ : ∀ i, μ i ≤ ρ • volume)
    (b : ℤ → Neighbors → Y → ℝ) (hb : ∀ i q, Measurable (b i q))
    (S : Finset ℤ) (ε : ℝ) :
    ((Measure.infinitePi μ).prod ν)
        {p | ∀ i ∈ S, ∃ q, p.1 i ∈ flipWindow ε (b i q p.2)} ≤
      (4 * (ρ * ENNReal.ofReal ε)) ^ S.card := by
  classical
  have hm : MeasurableSet {p : (ℤ → ℝ) × Y |
      ∀ i ∈ S, ∃ q, p.1 i ∈ flipWindow ε (b i q p.2)} := by
    simp only [Set.ofPred_forall, Set.ofPred_exists]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      MeasurableSet.iUnion fun q => ?_
    change MeasurableSet {p : (ℤ → ℝ) × Y | |2 * (p.1 i + b i q p.2)| < ε}
    have hshift : Measurable (fun p : (ℤ → ℝ) × Y => b i q p.2) :=
      (hb i q).comp measurable_snd
    apply measurableSet_lt _ measurable_const
    fun_prop
  rw [Measure.prod_apply_symm hm]
  refine (lintegral_mono (g := fun _ => (4 * (ρ * ENNReal.ofReal ε)) ^ S.card) ?_).trans_eq
    (by simp)
  intro y
  dsimp only
  have fiber : (fun h : ℤ → ℝ => (h, y)) ⁻¹'
      {p : (ℤ → ℝ) × Y | ∀ i ∈ S, ∃ q, p.1 i ∈ flipWindow ε (b i q p.2)} =
      Set.pi (S : Set ℤ) (fun i => ⋃ q, flipWindow ε (b i q y)) := by
    ext h
    simp [Set.mem_pi]
  rw [fiber, Measure.infinitePi_pi μ (fun i _ => MeasurableSet.iUnion fun q =>
    flipWindow_eq ε (b i q y) ▸ measurableSet_Ioo)]
  calc
    _ ≤ ∏ _i ∈ S, (4 * (ρ * ENNReal.ofReal ε)) :=
      Finset.prod_le_prod (fun i _ => four_windows_le _ _ (hμ i) _ _)
    _ = _ := by simp

end ImbrieModel
