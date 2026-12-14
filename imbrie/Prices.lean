import imbrie.ScaleClass
import imbrie.ScaleOne

/-! # Fitting the physical first-scale prices

An exponential diameter bound for the first collared components dominates the
log-squared budget at every diameter. The constants are independent of chain
length and work for arbitrary finite marginal density bound.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ImbrieModel.Multiscale

def firstPrices (t exterior : ℝ) : Prices t where
  κ k := 1/80 + 1/(80*((k:ℝ)+1))
  floor := 1/80
  floor_pos := by norm_num
  floor_le k := by simp only [le_add_iff_nonneg_right]; positivity
  weight_loss := by
    intro i j hij
    dsimp only
    apply add_le_add_right
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  strength k := Real.exp (-(7/8 + (k:ℝ)/4)*t)
  gain := 1/4
  gain_pos := by norm_num
  contract k := by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; push_cast; linarith
  slope _ := 1/2
  slope_nn _ := by norm_num
  slope_small _ := by norm_num
  hullRate := 1/1200
  hullRate_pos := by norm_num
  hullFactor := 24
  exteriorRate := 1/40
  exteriorRate_pos := by norm_num
  exteriorFactor := exterior

theorem firstPrices_seed {γ t : ℝ} (ext : ℝ) (ht : 0 ≤ t) (size : |γ| = Real.exp (-t)) :
    Real.exp ((firstPrices t ext).κ 0*t)*|γ| ≤ (firstPrices t ext).strength 0 := by
  rw [size, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  norm_num [firstPrices]
  linarith

theorem firstPrices_residual {t : ℝ} (ext : ℝ) (ht : 1000 ≤ t) :
    2 * Real.exp (-(11*t/8)) ≤ (firstPrices t ext).strength 1 := by
  have two : 2 ≤ Real.exp (t/4) := by linarith [Real.add_one_le_exp (t/4)]
  refine (mul_le_mul_of_nonneg_right two (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  norm_num [firstPrices]
  ring

/-- All scalar startup conditions can be met at once. The threshold depends
only on the density bound, and all box lengths and origins use one schedule. -/
theorem attained_first_scale_with_frame (P : DisorderLaw) (γ t : ℝ)
    (ht : max 1000 (960 * (P.densityBound : ℝ)) ≤ t) (size : |γ| = Real.exp (-t)) :
    let p := firstPrices t (firstFrameFactor t)
    ∀ o L, ∃ x : ScaleClass P γ t p o L 1,
      x.energy = firstInstalledEnergy γ (Real.exp (-t/20)) o ∧
      x.paid = firstCollarComponents (Real.exp (-t/20)) o L ∧ x.active = x.paid ∧
      ∀ᵐ ω ∂law P, (x.U ω).val =
        (((ParallelRepair.isolated (firstBad (Real.exp (-t/20)) o L ω)).toList.map
          (ParallelRepair.bareGate γ o ω)).prod : BoundedMBL.Multiscale.Frame L).val *
          NormedSpace.exp (∑ i ∈ regularSites L o (Real.exp (-t/20)) ω,
            BoundedMBL.swGenerator (bareEnergy ω o) (flipTerm γ ω o i)) := by
  intro p o L
  have ht' := (le_max_left _ _).trans ht
  apply physical_scale_one_with_frame P γ t p o L ht' size
  · change (firstPrices t _).κ 1 * t ≤ t/40
    norm_num [firstPrices]
    linarith
  · exact firstPrices_residual _ ht'
  · have hρ := (le_max_right _ _).trans ht
    linarith [Real.add_one_le_exp (t/40)]
  · rfl
  · rfl
  · rfl
  · rfl

theorem attained_first_scale (P : DisorderLaw) (γ t : ℝ)
    (ht : max 1000 (960 * (P.densityBound : ℝ)) ≤ t) (size : |γ| = Real.exp (-t)) :
    let p := firstPrices t (firstFrameFactor t)
    ∀ o L, ∃ x : ScaleClass P γ t p o L 1,
      x.energy = firstInstalledEnergy γ (Real.exp (-t/20)) o ∧
      x.paid = firstCollarComponents (Real.exp (-t/20)) o L ∧ x.active = x.paid := by
  intro p o L
  obtain ⟨x,e,B,A,_⟩ := attained_first_scale_with_frame P γ t ht size o L
  exact ⟨x,e,B,A⟩

/-- A single strictly positive threshold works for every smaller nonzero
coupling, for both signs and for all boxes. The case γ=0 is exact in Model. -/
theorem first_scale_for_small_coupling (P : DisorderLaw) :
    ∃ γ₀ > (0:ℝ), ∀ γ : ℝ, γ ≠ 0 → |γ| ≤ γ₀ →
      let t := -Real.log |γ|
      let p := firstPrices t (firstFrameFactor t)
      ∀ o L, Nonempty (ScaleClass P γ t p o L 1) := by
  let t₀ := max 1000 (960*(P.densityBound:ℝ))
  refine ⟨Real.exp (-t₀), Real.exp_pos _, ?_⟩
  intro γ ne small t p o L
  have pos := abs_pos.mpr ne
  have s := Real.log_le_log pos small
  rw [Real.log_exp] at s
  have ht : t₀ ≤ t := by dsimp [t]; linarith
  have size : |γ| = Real.exp (-t) := by simp only [t, neg_neg, Real.exp_log pos]
  obtain ⟨x,_⟩ := attained_first_scale P γ t ht size o L
  exact ⟨x⟩

end ImbrieModel.Multiscale
