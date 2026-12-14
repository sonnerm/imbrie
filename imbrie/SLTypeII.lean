import imbrie.SLMoment

/-! # Type II price with a volume prefactor

`SLMoment.typeII_price` for rectangle bounds that carry a common prefactor `B` (for product
laws on a box, `B = (2ρ₀)^|κ|`). -/

noncomputable section
open Finset MeasureTheory
open BoundedMBL.DressedWindowMoment
open scoped ENNReal

namespace ImbrieModel.SLTypeII

theorem typeII_price {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq κ] (μ : Measure Ω) (g : ι → Ω → ℝ) (mg : ∀ i, Measurable (g i))
    (D : Set Ω) (grp : ι → κ) (hκ : 0 < Fintype.card κ) (B K : ℝ≥0∞) (hB : B ≠ 0)
    (hB' : B ≠ ⊤) (bill : ∀ j, RectangleBound μ g D B K (univ.filter (grp · = j)))
    {s : ℝ} (hs : 0 < s) (hp : Fintype.card κ * s < 1)
    (Z : Ω → ℝ≥0∞) (A T : ℝ≥0∞) (hT : T ≠ 0) (hT' : T ≠ ⊤)
    (env : ∀ ω ∈ D, Z ω ≤ A * ∏ i, max 1 (ENNReal.ofReal (|g i ω|⁻¹))) :
    μ (D ∩ {ω | T < Z ω}) ≤
      B * ((A / T) ^ s * ((1 + cost K (Fintype.card κ * s)) ^ ((Fintype.card κ : ℝ)⁻¹)) ^
        Fintype.card ι) := by
  have bill' : ∀ j, RectangleBound (B⁻¹ • μ) g D 1 K (univ.filter (grp · = j)) := by
    intro j U hU r
    rw [Measure.smul_apply, smul_eq_mul, one_mul]
    calc B⁻¹ * μ (D ∩ {ω | ∀ i ∈ U, |g i ω| ≤ r i})
        ≤ B⁻¹ * (B * ∏ i ∈ U, (K * ENNReal.ofReal (r i))) := mul_le_mul_right (bill j U hU r) _
      _ = ∏ i ∈ U, (K * ENNReal.ofReal (r i)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hB hB', one_mul]
  have h := SLMoment.typeII_price (B⁻¹ • μ) g mg D grp hκ K bill' hs hp Z A T hT hT' env
  rw [Measure.smul_apply, smul_eq_mul] at h
  calc μ (D ∩ {ω | T < Z ω}) = B * (B⁻¹ * μ (D ∩ {ω | T < Z ω})) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hB hB', one_mul]
    _ ≤ _ := mul_le_mul_right h _

end ImbrieModel.SLTypeII
