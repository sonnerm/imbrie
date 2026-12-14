import imbrie.ext.weak_link.Model

/-! Resampling finitely many coordinates of the weak-link disorder. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace WeakLink

/-- Replace the coordinates in the finite set `I` by `v`. -/
def patch (I : Finset (ℕ × Fin 7)) (ω : Disorder) (v : I → ℝ) : Disorder :=
  fun j => if h : j ∈ I then v ⟨j, h⟩ else ω j

theorem measurable_patch (I : Finset (ℕ × Fin 7)) :
    Measurable (fun p : Disorder × (I → ℝ) => patch I p.1 p.2) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j ∈ I
  · have e : (fun p : Disorder × (I → ℝ) => patch I p.1 p.2 j) = fun p => p.2 ⟨j, h⟩ := by
      funext p
      simp only [patch, h, ↓reduceDIte]
    rw [e]
    exact (measurable_pi_apply _).comp measurable_snd
  · have e : (fun p : Disorder × (I → ℝ) => patch I p.1 p.2 j) = fun p => p.1 j := by
      funext p
      simp only [patch, h, ↓reduceDIte]
    rw [e]
    exact (measurable_pi_apply _).comp measurable_fst

/-- Replacing the coordinates in `I` by independent copies gives the same law. -/
theorem map_patch_law (I : Finset (ℕ × Fin 7)) :
    (law.prod (Measure.pi fun _ : I => unif)).map (fun p => patch I p.1 p.2) = law := by
  unfold law
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (measurable_patch I) (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have hpre : (fun p : Disorder × (I → ℝ) => patch I p.1 p.2) ⁻¹' Set.pi (↑s) t =
      Set.pi (↑(s \ I)) t ×ˢ
        Set.pi Set.univ (fun i : I => if (i : ℕ × Fin 7) ∈ s then t i else Set.univ) := by
    ext ⟨ω, v⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
      forall_const, Finset.mem_sdiff]
    constructor
    · intro h
      refine ⟨fun j hj => ?_, fun i => ?_⟩
      · have := h j hj.1
        simpa only [patch, hj.2, ↓reduceDIte] using this
      · by_cases hi : (i : ℕ × Fin 7) ∈ s
        · have := h i hi
          simpa only [patch, i.2, ↓reduceDIte, hi, ↓reduceIte] using this
        · simp only [hi, ↓reduceIte, Set.mem_univ]
    · rintro ⟨h1, h2⟩ j hj
      by_cases hI : j ∈ I
      · have := h2 ⟨j, hI⟩
        simpa only [patch, hI, ↓reduceDIte, hj, ↓reduceIte] using this
      · have := h1 j ⟨hj, hI⟩
        simpa only [patch, hI, ↓reduceDIte] using this
  have hI : ∏ i : I, unif (if (i : ℕ × Fin 7) ∈ s then t i else Set.univ) =
      ∏ j ∈ s ∩ I, unif (t j) := by
    rw [Finset.inter_comm, ← Finset.prod_ite_mem, ← Finset.prod_coe_sort I]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : (i : ℕ × Fin 7) ∈ s
    · simp only [hi, ↓reduceIte]
    · simp only [hi, ↓reduceIte, measure_univ]
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i), Measure.pi_pi, hI,
    mul_comm, Finset.prod_inter_mul_prod_sdiff]

/-- Resampling finitely many coordinates does not change the law. -/
theorem lintegral_resample_finset (I : Finset (ℕ × Fin 7)) (f : Disorder → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ ω, f ω ∂law =
      ∫⁻ ω, ∫⁻ v : I → ℝ, f (patch I ω v) ∂(Measure.pi fun _ : I => unif) ∂law := by
  calc ∫⁻ ω, f ω ∂law
      = ∫⁻ ω, f ω ∂((law.prod (Measure.pi fun _ : I => unif)).map
          (fun p => patch I p.1 p.2)) := by
        rw [map_patch_law]
    _ = ∫⁻ p, f (patch I p.1 p.2) ∂(law.prod (Measure.pi fun _ : I => unif)) :=
        lintegral_map hf (measurable_patch I)
    _ = ∫⁻ ω, ∫⁻ v : I → ℝ, f (patch I ω v) ∂(Measure.pi fun _ : I => unif) ∂law :=
        lintegral_prod _ (hf.comp (measurable_patch I)).aemeasurable

/-- The product of uniform distributions, as a measure. -/
theorem pi_unif_eq {ι : Type*} [Fintype ι] :
    (Measure.pi fun _ : ι => unif) =
      (2 : ℝ≥0∞)⁻¹ ^ Fintype.card ι •
        (volume : Measure (ι → ℝ)).restrict
          (Set.pi Set.univ (fun _ : ι => Set.Icc (-1 : ℝ) 1)) := by
  refine Measure.pi_eq fun t _ => ?_
  rw [volume_pi, Measure.restrict_pi_pi, Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [unif, Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]

/-- The product of uniform distributions is normalized Lebesgue measure on the cube. -/
theorem lintegral_pi_unif {ι : Type*} [Fintype ι] (g : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ v, g v ∂(Measure.pi fun _ : ι => unif) =
      (2 : ℝ≥0∞)⁻¹ ^ Fintype.card ι *
        ∫⁻ v in Set.pi Set.univ (fun _ : ι => Set.Icc (-1 : ℝ) 1), g v := by
  rw [pi_unif_eq, lintegral_smul_measure, smul_eq_mul]

end WeakLink