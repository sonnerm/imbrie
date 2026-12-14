import Mathlib

/-! Resampling one coordinate of a finite product of single-site laws. -/

open MeasureTheory Filter
open scoped ENNReal

namespace AndersonTransfer.Sites

/-- Replacing one site by an independent sample from the same law preserves
the mean of every measurable nonnegative observable, including infinite means. -/
theorem lintegral_resample (ν : Measure ℝ) [IsProbabilityMeasure ν] {L : ℕ} (x : Fin L)
    (Q : (Fin L → ℝ) → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ w, Q w ∂Measure.pi (fun _ => ν)) =
      ∫⁻ w, ∫⁻ v, Q (Function.update w x v) ∂ν ∂Measure.pi (fun _ => ν) := by
  let μ := fun _ : Fin L => ν
  let H := lmarginal μ {x} Q
  have hH : Measurable H := hQ.lmarginal μ
  have hh : (∫⁻ w, Q w ∂Measure.pi μ) = ∫⁻ w, H w ∂Measure.pi μ := by
    refine lintegral_eq_of_lmarginal_eq {x} hQ hH ?_
    ext1 w
    change H w = lmarginal μ {x} H w
    rw [lmarginal_singleton]
    have hup (v : ℝ) : H (Function.update w x v) = H w :=
      lmarginal_update_of_mem μ (Finset.mem_singleton_self x) Q w v
    simp only [hup, lintegral_const, measure_univ, mul_one, μ]
  simpa only [H, lmarginal_singleton, μ] using hh

/-- A property that holds almost surely for one site holds at all sites
simultaneously in the finite chain. -/
theorem ae_forall_site (ν : Measure ℝ) [IsProbabilityMeasure ν] (L : ℕ) (P : ℝ → Prop)
    (hP : ∀ᵐ v ∂ν, P v) : ∀ᵐ w ∂Measure.pi (fun _ : Fin L => ν), ∀ j, P (w j) := by
  rw [ae_all_iff]
  intro j
  exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin L => ν) (i := j) hP

end AndersonTransfer.Sites
