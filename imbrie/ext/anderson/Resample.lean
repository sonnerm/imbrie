import imbrie.ext.anderson.Ensemble

/-! Resampling a single coordinate of the i.i.d. disorder, and almost sure support. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Anderson

/-- Replacing coordinate `n` of an independent sequence by an independent copy gives the same law. -/
theorem map_update_infinitePi (ν : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (n : ℕ) :
    ((Measure.infinitePi ν).prod (ν n)).map (fun p : Disorder × ℝ => Function.update p.1 n p.2) =
      Measure.infinitePi ν := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply measurable_update' (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  by_cases hn : n ∈ s
  · have hpre : (fun p : Disorder × ℝ => Function.update p.1 n p.2) ⁻¹' Set.pi (↑s) t =
        Set.pi (↑(s.erase n)) t ×ˢ t n := by
      ext ⟨ω, v⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, ?_⟩
        · have := h i (Finset.mem_of_mem_erase hi)
          rwa [Function.update_of_ne (Finset.ne_of_mem_erase hi)] at this
        · simpa using h n hn
      · rintro ⟨h1, h2⟩ i hi
        by_cases e : i = n
        · subst e
          simpa using h2
        · rw [Function.update_of_ne e]
          exact h1 i (Finset.mem_erase.2 ⟨e, hi⟩)
    rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i), mul_comm,
      Finset.mul_prod_erase s (fun i => ν i (t i)) hn]
  · have hpre : (fun p : Disorder × ℝ => Function.update p.1 n p.2) ⁻¹' Set.pi (↑s) t =
        Set.pi (↑s) t ×ˢ Set.univ := by
      ext ⟨ω, v⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
        and_true]
      refine forall₂_congr fun i hi => ?_
      have e : i ≠ n := fun e => hn (e ▸ hi)
      rw [Function.update_of_ne e]
    rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i), measure_univ,
      mul_one]

/-- Resampling one coordinate of an independent sequence does not change its law. -/
theorem lintegral_resample_infinitePi (ν : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (n : ℕ)
    (f : Disorder → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(Measure.infinitePi ν) =
      ∫⁻ ω, ∫⁻ v, f (Function.update ω n v) ∂(ν n) ∂(Measure.infinitePi ν) := by
  calc ∫⁻ ω, f ω ∂(Measure.infinitePi ν)
      = ∫⁻ ω, f ω ∂(((Measure.infinitePi ν).prod (ν n)).map
          (fun p : Disorder × ℝ => Function.update p.1 n p.2)) := by
        rw [map_update_infinitePi]
    _ = ∫⁻ p, f (Function.update p.1 n p.2) ∂((Measure.infinitePi ν).prod (ν n)) :=
        lintegral_map hf measurable_update'
    _ = ∫⁻ ω, ∫⁻ v, f (Function.update ω n v) ∂(ν n) ∂(Measure.infinitePi ν) :=
        lintegral_prod _ (hf.comp measurable_update').aemeasurable

/-- Replacing coordinate `n` of an i.i.d. sequence by an independent copy gives the same law. -/
theorem map_update_disorderLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    ((disorderLaw ν).prod ν).map (fun p : Disorder × ℝ => Function.update p.1 n p.2) =
      disorderLaw ν :=
  map_update_infinitePi (fun _ => ν) n

/-- Resampling one coordinate of an i.i.d. sequence does not change its law. -/
theorem lintegral_resample (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ)
    (f : Disorder → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(disorderLaw ν) =
      ∫⁻ ω, ∫⁻ v, f (Function.update ω n v) ∂ν ∂(disorderLaw ν) :=
  lintegral_resample_infinitePi (fun _ => ν) n f hf

/-- Almost surely every coordinate lies in a set of full `ν`-measure. -/
theorem ae_forall_mem (ν : Measure ℝ) [IsProbabilityMeasure ν] (s : Set ℝ)
    (hs : MeasurableSet s) (h : ν sᶜ = 0) :
    ∀ᵐ ω ∂(disorderLaw ν), ∀ n : ℕ, ω n ∈ s := by
  rw [ae_all_iff]
  intro n
  have hn : (disorderLaw ν).map (fun ω => ω n) sᶜ = 0 := by rw [siteLaw]; exact h
  rw [Measure.map_apply (measurable_pi_apply n) hs.compl] at hn
  rw [ae_iff]
  exact hn

end Anderson