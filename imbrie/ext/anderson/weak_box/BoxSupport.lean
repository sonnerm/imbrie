import imbrie.ext.anderson.weak_box.FiniteResample
import imbrie.ext.anderson.Uniform

/-! Support of the repository's box law and its finite products. -/

open MeasureTheory Filter
open scoped ENNReal
namespace Anderson

theorem boxLaw_ae_abs_le (W : ℝ) : ∀ᵐ v ∂boxLaw W, |v| ≤ W := by
  rw [boxLaw, ae_withDensity_iff ((measurable_boxDensity W).coe_nnreal_ennreal)]
  apply Eventually.of_forall
  intro v h
  by_contra hv
  simp [boxDensity, hv] at h

theorem boxLaw_ae_all_sites_abs_le {W : ℝ} (hW : 0 < W) (L : ℕ) :
    ∀ᵐ w ∂Measure.pi (fun _ : Fin L => boxLaw W), ∀ j, |w j| ≤ W := by
  let := isProbabilityMeasure_boxLaw hW
  exact AndersonTransfer.Sites.ae_forall_site (boxLaw W) L _ (boxLaw_ae_abs_le W)

end Anderson
