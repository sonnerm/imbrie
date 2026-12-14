import imbrie.ext.anderson.weak_box.RatioKernel

/-! Integration of the weighted Riccati recurrence against the finite product
of independent site laws. Potentials are indexed from the incoming end. -/
open MeasureTheory Set Function
open scoped ENNReal

namespace AndersonTransfer

/-- A finite string of site steps. At each step the new ratio is
1/(E-v-u), where u is the incoming ratio, and it contributes its absolute value. -/
noncomputable def ratioPath (E : ℝ) (g : ℝ → ℝ≥0∞) :
    (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ≥0∞
  | 0, _, u => g u
  | n + 1, v, u =>
    let s := (E - u - v 0)⁻¹
    ENNReal.ofReal |s| * ratioPath E g n (Fin.tail v) s

theorem ratioPath_measurable (E : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    Measurable (fun z : (Fin n → ℝ) × ℝ => ratioPath E g n z.1 z.2) := by
  induction n with
  | zero => exact hg.comp measurable_snd
  | succ n ih =>
    unfold ratioPath
    apply Measurable.mul
    · fun_prop
    · have htail : Measurable (fun z : (Fin (n+1) → ℝ) × ℝ => Fin.tail z.1) := by
        apply measurable_pi_iff.mpr
        intro i
        exact (measurable_pi_apply i.succ).comp measurable_fst
      have hnext : Measurable (fun z : (Fin (n+1) → ℝ) × ℝ => (E - z.2 - z.1 0)⁻¹) := by
        fun_prop
      exact ih.comp (htail.prodMk hnext)

theorem ratioPath_at_measurable (E : ℝ) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) (n : ℕ) (u : ℝ) : Measurable (fun v => ratioPath E g n v u) := by
  have hp : Measurable (fun v : Fin n → ℝ => (v, u)) := measurable_id.prodMk measurable_const
  exact (ratioPath_measurable E hg n).comp hp

/-- An independent site at coordinate zero can be integrated first. -/
theorem lintegral_fin_head (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ)
    (H : (Fin (n+1) → ℝ) → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ v, H v ∂Measure.pi (fun _ => ν)) =
      ∫⁻ a, ∫⁻ w, H (Fin.cons a w) ∂Measure.pi (fun _ => ν) ∂ν := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).symm
  have hm : Measurable (fun z : ℝ × (Fin n → ℝ) => H (e z)) := hH.comp e.measurable
  calc
    _ = ∫⁻ z, H (e z) ∂ν.prod (Measure.pi fun _ : Fin n => ν) :=
      hp.lintegral_map_equiv H
    _ = _ := by
      rw [lintegral_prod _ hm.aemeasurable]
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']

/-- Integrating the actual finite sample gives the n-fold averaged test. -/
theorem ratioPath_average (E : ℝ) {ρ g : ℝ → ℝ≥0∞}
    (hρ : Measurable ρ) (hg : Measurable g)
    [IsProbabilityMeasure (volume.withDensity ρ)] (n : ℕ) (u : ℝ) :
    (∫⁻ v, ratioPath E g n v u ∂Measure.pi (fun _ => volume.withDensity ρ)) =
      (ratioTest E ρ)^[n] g u := by
  induction n generalizing u with
  | zero => simp [ratioPath]
  | succ n ih =>
    rw [lintegral_fin_head (volume.withDensity ρ) n _ (ratioPath_at_measurable E hg (n+1) u),
      Function.iterate_succ_apply']
    change _ = ∫⁻ a : ℝ, ρ a * ENNReal.ofReal |(E-u-a)⁻¹| *
      (ratioTest E ρ)^[n] g ((E-u-a)⁻¹)
    simp only [ratioPath, Fin.cons_zero, Fin.tail_cons]
    have hm (s : ℝ) : Measurable (fun v => ratioPath E g n v s) :=
      ratioPath_at_measurable E hg n s
    simp_rw [lintegral_const_mul _ (hm _), ih]
    have hi (j : ℕ) : Measurable ((ratioTest E ρ)^[j] g) := by
      induction j with
      | zero => exact hg
      | succ j hj =>
        rw [Function.iterate_succ_apply']
        exact ratioTest_measurable E hρ hj
    have hm' : Measurable (fun a : ℝ => ENNReal.ofReal |(E-u-a)⁻¹| *
        (ratioTest E ρ)^[n] g ((E-u-a)⁻¹)) := by
      have hn := hi n
      fun_prop
    rw [lintegral_withDensity_eq_lintegral_mul volume hρ hm']
    simp only [Pi.mul_apply, mul_assoc]

/-- An incoming density and any finite segment give the iterated output density.
This includes the empty segment. -/
theorem ratioPath_density_pairing (E : ℝ) {ρ h g : ℝ → ℝ≥0∞}
    (hρ : Measurable ρ) (hh : Measurable h) (hg : Measurable g)
    [IsProbabilityMeasure (volume.withDensity ρ)] (n : ℕ) :
    (∫⁻ u, h u * ∫⁻ v, ratioPath E g n v u ∂Measure.pi (fun _ => volume.withDensity ρ)) =
      ∫⁻ s, (ratioDensity E ρ)^[n] h s * g s := by
  simp_rw [ratioPath_average E hρ hg n]
  exact weighted_ratio_iterate E hρ hh hg n

end AndersonTransfer
