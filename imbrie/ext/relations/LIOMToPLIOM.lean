/-
Basic facts about localization by pseudo-local integrals of motion (PLIOM),
the stretched-exponential versions of the LIOM definitions.

* `MBL.IsLIOMLocalized.pliom`, `MBL.IsLIOMLocalizedSample.pliom`: every
  LIOM-localized system is PLIOM localized (stretching exponent `β = 1`).
* `MBL.isPLIOMLocalizedSample_ae`: ensemble PLIOM localization implies sample
  PLIOM localization at the same exponent for almost every sample. This is `MBL.ae_tail_bound` of
  `relations/EnsembleToSample.lean` with the stretched-exponential weight.
-/
import imbrie.ext.relations.EnsembleToSample

open MeasureTheory Matrix Filter

noncomputable section

namespace MBL

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### LIOM implies PLIOM -/

/-- A LIOM witness is a PLIOM witness with stretching exponent one. -/
def LIOMWitness.toPLIOM {μ : Measure Ω} {H : (L : ℕ) → Ω → Op L}
    (w : LIOMWitness μ H) : PLIOMWitness μ H where
  ξ := w.ξ
  K := w.K
  α := w.α
  β := 1
  ξ_pos := w.ξ_pos
  α_pos := w.α_pos
  β_pos := zero_lt_one
  β_le_one := le_rfl
  U := w.U
  conserved := w.conserved
  tail_bound := by
    intro L i M hM
    simpa only [Real.rpow_one] using w.tail_bound L i M hM

/-- A LIOM sample witness is a PLIOM sample witness with stretching exponent one. -/
def LIOMSampleWitness.toPLIOM {H : (L : ℕ) → Op L}
    (w : LIOMSampleWitness H) : PLIOMSampleWitness H where
  ξ := w.ξ
  K := w.K
  p := w.p
  β := 1
  ξ_pos := w.ξ_pos
  β_pos := zero_lt_one
  β_le_one := le_rfl
  U := w.U
  conserved := w.conserved
  tail_bound := by
    intro L i a r
    simpa only [Real.rpow_one] using w.tail_bound L i a r

theorem IsLIOMLocalized.pliom {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : (L : ℕ) → Ω → Op L} (h : IsLIOMLocalized μ H) : IsPLIOMLocalized μ H 1 := by
  obtain ⟨w⟩ := h
  exact ⟨w.toPLIOM, rfl⟩

/-- Rescaling the localization length compares the two weights at every integer radius. -/
private theorem stretchedWeight_le_of_le {ξ β γ : ℝ} (hξ : 0 < ξ) (hβ : 0 < β)
    (hle : β ≤ γ) (r : ℕ) :
    Real.exp (((r : ℝ) / ξ ^ (γ / β)) ^ β) ≤ Real.exp (((r : ℝ) / ξ) ^ γ) := by
  apply Real.exp_le_exp.mpr
  rw [Real.div_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hξ.le _),
    Real.div_rpow (Nat.cast_nonneg _) hξ.le, ← Real.rpow_mul hξ.le, div_mul_cancel₀ _ hβ.ne']
  apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hξ.le _)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [Real.zero_rpow hβ.ne', Real.zero_rpow (hβ.trans_le hle).ne']
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) hle

/-- A smaller positive exponent works with the same dressing. Rescaling the
length absorbs the change in the power of the old localization length. -/
theorem IsPLIOMLocalized.of_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : (L : ℕ) → Ω → Op L} {β γ : ℝ} (h : IsPLIOMLocalized μ H γ)
    (hβ : 0 < β) (hle : β ≤ γ) : IsPLIOMLocalized μ H β := by
  obtain ⟨w, rfl⟩ := h
  refine ⟨{ w with β := β, β_pos := hβ, β_le_one := hle.trans w.β_le_one,
                   ξ := w.ξ ^ (w.β / β), ξ_pos := Real.rpow_pos_of_pos w.ξ_pos _,
                   tail_bound := ?_ }, rfl⟩
  intro L i M hM
  refine (measure_mono ?_).trans (w.tail_bound L i M hM)
  rintro ω ⟨a,r,hr⟩
  exact ⟨a, r, hr.trans_le (mul_le_mul_of_nonneg_right
    (stretchedWeight_le_of_le w.ξ_pos hβ hle r) (tail_nonneg ..))⟩

theorem IsLIOMLocalized.aliom {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : (L : ℕ) → Ω → Op L} (h : IsLIOMLocalized μ H) : IsALIOMLocalized μ H :=
  fun _ hβ hβ' => h.pliom.of_le hβ hβ'.le

theorem IsLIOMLocalizedSample.pliom {H : (L : ℕ) → Op L} (h : IsLIOMLocalizedSample H) :
    IsPLIOMLocalizedSample H 1 := by
  obtain ⟨w⟩ := h
  exact ⟨w.toPLIOM, rfl⟩

/-- A sample localized at exponent `γ` is localized at every smaller positive exponent. -/
theorem IsPLIOMLocalizedSample.of_le {H : (L : ℕ) → Op L} {β γ : ℝ}
    (h : IsPLIOMLocalizedSample H γ) (hβ : 0 < β) (hle : β ≤ γ) : IsPLIOMLocalizedSample H β := by
  obtain ⟨w, rfl⟩ := h
  refine ⟨{ w with β := β, β_pos := hβ, β_le_one := hle.trans w.β_le_one,
                   ξ := w.ξ ^ (w.β / β), ξ_pos := Real.rpow_pos_of_pos w.ξ_pos _,
                   tail_bound := ?_ }, rfl⟩
  intro L i a r
  exact (mul_le_mul_of_nonneg_right (stretchedWeight_le_of_le w.ξ_pos hβ hle r)
    (tail_nonneg ..)).trans (w.tail_bound L i a r)

/-! ### Ensemble implies sample, almost surely -/

/-- **Ensemble PLIOM localization implies sample PLIOM localization almost surely.** -/
theorem isPLIOMLocalizedSample_ae {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : (L : ℕ) → Ω → Op L} {β : ℝ} (h : IsPLIOMLocalized μ H β) :
    ∀ᵐ ω ∂μ, IsPLIOMLocalizedSample (fun L => H L ω) β := by
  obtain ⟨w, rfl⟩ := h
  filter_upwards [ae_all_iff.mpr w.conserved,
    ae_tail_bound w.U (fun r => Real.exp (((r : ℝ) / w.ξ) ^ w.β))
      (fun _ => (Real.exp_pos _).le) w.α_pos w.tail_bound] with ω hc ⟨K, hK⟩
  exact ⟨{ ξ := w.ξ, K := K, p := ⌈3 / w.α⌉₊, β := w.β, ξ_pos := w.ξ_pos, β_pos := w.β_pos,
           β_le_one := w.β_le_one, U := fun L => w.U L ω, conserved := hc, tail_bound := hK }, rfl⟩

end MBL

end
