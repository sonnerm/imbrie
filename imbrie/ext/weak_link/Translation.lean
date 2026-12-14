import imbrie.ext.weak_link.Polya

/-!
# The translation trick

If a measurable function `F : (ι → ℝ) → ℂ` restricted to every line `r ↦ y + r • v` in a fixed
direction `v` (with `|v i| ≤ 1`) is a polynomial of degree at most `d` whose coefficient of
degree `d` has norm at least `a`, then `{‖F‖ ≤ t}` occupies only a small part of the cube
`Q = [-1,1]^ι`.

The proof computes the measure of
`S = {(r, y) | r ∈ [0,1], y ∈ [-2,2]^ι, y + r • v ∈ A} ⊆ ℝ × (ι → ℝ)` in two ways (Tonelli),
using translation invariance of Lebesgue measure and `WeakLink.volume_norm_eval_le`.
-/

namespace WeakLink

open MeasureTheory
open scoped ENNReal

/-- Translating the cube for one unit of time bounds its event volume by
the worst one-dimensional section times the enlarged cube volume. -/
theorem volume_cube_of_slices {ι : Type*} [Fintype ι] (A : Set (ι → ℝ)) (hAm : MeasurableSet A)
    (v : ι → ℝ) (hv : ∀ i, |v i| ≤ 1) (b : ℝ≥0∞)
    (hline : ∀ y : ι → ℝ, volume {r : ℝ | r∈Set.Icc 0 1 ∧ y+r • v∈A} ≤ b) :
    volume (A ∩ Set.univ.pi (fun _ : ι => Set.Icc (-1:ℝ) 1)) ≤ (4:ℝ≥0∞)^Fintype.card ι*b := by
  classical
  set Q : Set (ι → ℝ) := Set.pi Set.univ (fun _ : ι => Set.Icc (-1 : ℝ) 1) with hQ
  set Q' : Set (ι → ℝ) := Set.pi Set.univ (fun _ : ι => Set.Icc (-2 : ℝ) 2) with hQ'
  have hQ'm : MeasurableSet Q' := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hQ'v : volume Q' = (4 : ℝ≥0∞) ^ Fintype.card ι := by
    rw [hQ', volume_pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ]
    norm_num
  set S : Set (ℝ × (ι → ℝ)) :=
    {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Q' ∧ p.2 + p.1 • v ∈ A} with hS
  have hSm : MeasurableSet S := by
    have h1 : MeasurableSet {p : ℝ × (ι → ℝ) | p.1 ∈ Set.Icc (0 : ℝ) 1} :=
      measurable_fst measurableSet_Icc
    have h2 : MeasurableSet {p : ℝ × (ι → ℝ) | p.2 ∈ Q'} := measurable_snd hQ'm
    have h3 : MeasurableSet {p : ℝ × (ι → ℝ) | p.2 + p.1 • v ∈ A} :=
      (measurable_snd.add (measurable_fst.smul_const v)) hAm
    exact h1.inter (h2.inter h3)
  -- Upper bound: integrate over `y` first, using the one-dimensional polynomial estimate.
  have hup : (volume.prod volume) S ≤ (4 : ℝ≥0∞) ^ Fintype.card ι * b := by
    rw [Measure.prod_apply_symm hSm]
    calc ∫⁻ y, volume ((fun x : ℝ => (x, y)) ⁻¹' S)
        ≤ ∫⁻ y, Q'.indicator (fun _ => b) y := by
          apply lintegral_mono
          intro y
          by_cases hy : y ∈ Q'
          · rw [Set.indicator_of_mem hy]
            apply (measure_mono ?_).trans (hline y)
            exact fun r hr => ⟨hr.1,hr.2.2⟩
          · rw [Set.indicator_of_notMem hy]
            have hemp : (fun x : ℝ => (x, y)) ⁻¹' S = ∅ := by
              ext s
              simp [hS, hy]
            simp [hemp]
      _ = b * volume Q' := by rw [lintegral_indicator hQ'm, setLIntegral_const]
      _ = (4 : ℝ≥0∞) ^ Fintype.card ι * b := by rw [hQ'v, mul_comm]
  -- Lower bound: for each `r ∈ [0,1]`, translate by `r • v`.
  have key : ∀ r ∈ Set.Icc (0 : ℝ) 1, volume (A ∩ Q) ≤ volume (Prod.mk r ⁻¹' S) := by
    intro r hr
    have hpre : volume ((fun y : ι → ℝ => y + r • v) ⁻¹' (A ∩ Q)) = volume (A ∩ Q) :=
      measure_preimage_add_right volume (r • v) (A ∩ Q)
    have hsub : (fun y : ι → ℝ => y + r • v) ⁻¹' (A ∩ Q) ⊆ Prod.mk r ⁻¹' S := by
      intro y hy
      refine ⟨hr, ?_, hy.1⟩
      intro i _
      have hi : (y + r • v) i ∈ Set.Icc (-1 : ℝ) 1 := hy.2 i (Set.mem_univ i)
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      have hvi := abs_le.1 (hv i)
      have h1 : r * v i ≤ r * 1 := mul_le_mul_of_nonneg_left hvi.2 hr.1
      have h2 : r * (-1) ≤ r * v i := mul_le_mul_of_nonneg_left hvi.1 hr.1
      have hr1 := hr.2
      constructor
      · linarith [hi.1]
      · linarith [hi.2]
    rw [← hpre]
    exact measure_mono hsub
  have hlow : volume (A ∩ Q) ≤ (volume.prod volume) S := by
    rw [Measure.prod_apply hSm]
    calc volume (A ∩ Q)
        = ∫⁻ _ in Set.Icc (0 : ℝ) 1, volume (A ∩ Q) := by
          rw [setLIntegral_const, Real.volume_Icc]
          norm_num
      _ ≤ ∫⁻ r in Set.Icc (0 : ℝ) 1, volume (Prod.mk r ⁻¹' S) :=
          setLIntegral_mono' measurableSet_Icc key
      _ ≤ ∫⁻ r, volume (Prod.mk r ⁻¹' S) := setLIntegral_le_lintegral _ _
  exact hlow.trans hup

/-- Translation trick. If `F` restricted to every line in the direction `v` is a
polynomial of degree at most `d` whose coefficient of degree `d` has norm at least `a`,
then `F` is small only on a small part of the cube `[-1,1]^ι`. -/
theorem volume_cube_poly_le {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℂ) (hF : Measurable F)
    (v : ι → ℝ) (hv : ∀ i, |v i| ≤ 1) (d : ℕ) (hd : 1 ≤ d) (a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t)
    (hpoly : ∀ y : ι → ℝ, ∃ p : Polynomial ℂ, p.natDegree ≤ d ∧ a ≤ ‖p.coeff d‖ ∧
      ∀ r : ℝ, F (y + r • v) = p.eval (r : ℂ)) :
    volume ({θ : ι → ℝ | ‖F θ‖ ≤ t} ∩ Set.pi Set.univ (fun _ : ι => Set.Icc (-1 : ℝ) 1)) ≤
      (4 : ℝ≥0∞) ^ Fintype.card ι * ENNReal.ofReal (2 * d * (t / a) ^ ((1 : ℝ) / d)) := by
  apply volume_cube_of_slices _ (measurableSet_le hF.norm measurable_const) v hv
  intro y
  obtain ⟨p,hdeg,hlead,hp⟩ := hpoly y
  refine (measure_mono ?_).trans (volume_norm_eval_le p d hd hdeg a t ha ht hlead)
  intro r hr
  change ‖p.eval (r:ℂ)‖ ≤ t
  rw [← hp r]
  exact hr.2

end WeakLink
