import imbrie.Model
import imbrie.ext.bounded_mbl.ScaleClass

/-! # The weak tail law for a hull-dependent conservation bound -/

noncomputable section
open MBL MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped ENNReal

namespace ImbrieModel.Multiscale.LogSquaredSweep

/-- A bound proportional to the size of a ball covering the terminal
dressed spin has a volume-independent weak tail under the anchored hull law. -/
theorem conservation_law_of_hulls {P : DisorderLaw} {L : ℕ}
    (H : Disorder → Hulls L) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hull : ∀ (i : Fin L) (m : ℕ),
      law P {ω | ∃ I ∈ H ω, NearHull i I ∧ m ≤ I.card} ≤
        ENNReal.ofReal (C * Real.exp (-(1 + Real.log (1 + (m:ℝ))^2))))
    (error : Disorder → Fin L → ℝ)
    (comm : ∀ᵐ ω ∂law P, ∀ (i : Fin L) (m : ℕ),
      (∀ I ∈ H ω, i ∈ I → I.card ≤ m) →
        error ω i ≤ 2 * (2 * (m:ℝ) + 1) * ε)
    (i : Fin L) (M : ℝ) (hM : 0 < M) :
    law P {ω | M * ε < error ω i} ≤ ENNReal.ofReal (max 4 (8*C)/M) := by
  by_cases low : M ≤ 4
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    have bound : M ≤ max (4:ℝ) (8*C) := low.trans (le_max_left ..)
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hM).mpr (by simpa only [one_mul] using bound))
  let m := ⌊M/8⌋₊
  have small : (m:ℝ) ≤ M/8 := Nat.floor_le (by positivity)
  have large : M/8 < (m:ℝ) + 1 := Nat.lt_floor_add_one _
  let n := m+1
  apply (measure_mono_ae (t := {ω | ∃ I ∈ H ω, NearHull i I ∧ n ≤ I.card}) ?_).trans
    ((hull i n).trans ?_)
  · filter_upwards [comm] with ω bound hit
    by_contra absent
    have card : ∀ I ∈ H ω, i ∈ I → I.card ≤ m := by
      intro I hI hi
      by_contra! big
      exact absent ⟨I, hI, ⟨i, hi, by simp [ball]⟩, big⟩
    exact hit.not_ge ((bound i m card).trans
      (mul_le_mul_of_nonneg_right (by linarith only [small, lt_of_not_ge low]) hε.le))
  · apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ hM).mpr
    let x := 1 + (n:ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    have cap : M ≤ 8*x := by
      dsimp only [x,n]
      push_cast
      linarith only [large]
    have price : x * Real.exp (-(1 + Real.log x ^ 2)) ≤ 1 := by
      calc
        _ = Real.exp (Real.log x - (1 + Real.log x ^ 2)) := by
          rw [Real.exp_sub, Real.exp_log hx, Real.exp_neg, div_eq_mul_inv]
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by
          nlinarith only [sq_nonneg (Real.log x - 1/2)])
        _ = 1 := Real.exp_zero
    change C * Real.exp (-(1 + Real.log x ^ 2)) * M ≤ _
    calc
      _ ≤ C * Real.exp (-(1 + Real.log x ^ 2)) * (8*x) :=
        mul_le_mul_of_nonneg_left cap (by positivity)
      _ = (8*C) * (x * Real.exp (-(1 + Real.log x ^ 2))) := by ring
      _ ≤ 8*C := by simpa using mul_le_mul_of_nonneg_left price (by positivity : 0 ≤ 8*C)
      _ ≤ _ := le_max_right ..

end ImbrieModel.Multiscale.LogSquaredSweep
