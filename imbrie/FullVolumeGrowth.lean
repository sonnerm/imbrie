import imbrie.FullVolumeScheduleRoom
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import imbrie.FullVolumeHullRates

/-! # Spatial envelope and size of the full volume cutoff -/

noncomputable section
open Filter

namespace ImbrieModel.Multiscale.LogPower

/-- The history uses the same enlargement as in the fixed-depth construction. -/
def fullSpatialSize (t : ℝ) : ℕ → ℕ
  | 0 => LogPowerHull.spatialSize t 0
  | j+1 => 16*(fullSpatialSize t j+fullWindow t j)

theorem two_le_fullSpatialSize (t : ℝ) (j : ℕ) : 2 ≤ fullSpatialSize t j := by
  induction j with
  | zero => exact LogPowerHull.two_le_spatialSize t 0
  | succ j ih => unfold fullSpatialSize; omega

private theorem eventually_log_le_sqrt :
    ∀ᶠ t : ℝ in atTop, Real.log t ≤ Real.sqrt t/4096 := by
  have cost := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).bound
    (show 0 < (1/4096:ℝ) by norm_num)
  filter_upwards [cost,eventually_ge_atTop (1:ℝ)] with t ht t1
  have h : Real.log t ≤ (1/4096)*Real.sqrt t := by
    simpa only [← Real.sqrt_eq_rpow,Real.norm_of_nonneg (Real.log_nonneg t1),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] using ht
  linarith only [h]

/-- Each mass exponent and its associated test window are below the
exponential radius allowance throughout the schedule. -/
theorem eventually_full_exponent_upper : ∀ᶠ t : ℝ in atTop, ∀ j ≤ fullDepth t,
    fullExponent t j ≤ Real.exp (Real.sqrt t/1024) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_log_le_sqrt] with t ht small
  intro j hj
  have tp := zero_lt_one.trans_le ht
  have depth : (j:ℝ) ≤ Real.sqrt t/10000000 :=
    (Nat.cast_le.mpr hj).trans (fullDepth_le t)
  have ln := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)
  have jLn := mul_le_mul_of_nonneg_left ln (Nat.cast_nonneg (α:=ℝ) j)
  have b0 : LogCubedEpochRates.exponent 0 t ≤ t^2 := by
    unfold LogCubedEpochRates.exponent LogCubedEpochRates.coefficients
    nlinarith only [sq_nonneg t]
  calc
    _ ≤ (3/2:ℝ)^j*t^2 := mul_le_mul_of_nonneg_left b0 (by positivity)
    _ ≤ _ := by
      have eq : t^2 = Real.exp (2*Real.log t) := by
        rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log tp]
      rw [eq,← Real.exp_log (by norm_num : (0:ℝ) < 3/2),
        ← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
      linarith only [jLn,depth,small,Real.sqrt_nonneg t]

theorem eventually_full_spatial_room : ∀ᶠ t : ℝ in atTop, ∀ j ≤ fullDepth t,
    (fullSpatialSize t j:ℝ) ≤ fullSpatialCap t ∧
    ((j+1:ℕ):ℝ) ≤ Real.sqrt t ∧
    4+16*(2*(fullSpatialSize t j:ℝ)+1) ≤ Real.exp (fullExponent t j/16) := by
  filter_upwards [eventually_full_exponent_upper,eventually_full_schedule_room,eventually_log_le_sqrt,
    eventually_ge_atTop (2000000:ℝ),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (10000000:ℝ)] with t upper room small ht root
  intro j hj
  have jDepth : (j:ℝ) ≤ Real.sqrt t/10000000 :=
    (Nat.cast_le.mpr hj).trans (fullDepth_le t)
  have horizon : (j:ℝ) ≤ Real.sqrt t/8192 := by
    linarith only [jDepth,Real.sqrt_nonneg t]
  have t0 : 0 < t := by linarith only [ht]
  have base : (fullSpatialSize t 0:ℝ) ≤ Real.exp (Real.sqrt t/1024) := by
    have b := LogPowerHull.spatialSize_le_polynomial ht 0
    simp only [LogPowerHull.spatialCoeff,zero_add,pow_one] at b
    have c : (fullSpatialSize t 0:ℝ) ≤ t^2 := by
      change (LogPowerHull.spatialSize t 0:ℝ) ≤ _
      have h := mul_le_mul_of_nonneg_right (show 16 ≤ t by linarith only [ht]) t0.le
      nlinarith only [b,h]
    refine c.trans ?_
    have eq : t^2 = Real.exp (2*Real.log t) := by
      rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log t0]
    rw [eq,Real.exp_le_exp]
    linarith only [small,Real.sqrt_nonneg t]
  have w : ∀ i < j, (fullWindow t i:ℝ) ≤ Real.exp (Real.sqrt t/1024) := by
    intro i ij
    have hi := ij.le.trans hj
    have fees := room i hi
    refine (fees.windowUpper.trans ?_).trans (upper i hi)
    linarith only [fees.gapSmall,fees.gapLarge,ht]
  have size := full_spatial_recurrence (S := fullSpatialSize t) (W := fullWindow t) horizon base w
    (fun _ _ => le_rfl)
  have count : ((j+1:ℕ):ℝ) ≤ Real.sqrt t := by
    push_cast
    linarith only [jDepth,root]
  have current := room j hj
  have mass : t ≤ fullExponent t j := by
    linarith only [current.gapLarge,current.gapSmall,ht]
  exact ⟨size,count,full_response_overhead (by linarith only [root]) mass size⟩

/-- The full cutoff grows at least as a double exponential in sqrt(t). -/
theorem eventually_fullCutoff_growth : ∀ᶠ t : ℝ in atTop,
    Real.exp (Real.exp (Real.sqrt t/80000000)) ≤ fullCutoff t := by
  filter_upwards [eventually_ge_atTop (10000000000:ℝ),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (20000000:ℝ)] with t ht root
  let A0 := LogCubedEpochRates.exponent 0 t
  have base : 1 ≤ A0/2 := by
    unfold A0 LogCubedEpochRates.exponent LogCubedEpochRates.coefficients
    have h := mul_le_mul_of_nonneg_right ht (show 0 ≤ t by linarith only [ht])
    nlinarith only [h,ht]
  have A0p : 0 < A0/2 := by linarith only [base]
  have ln : (1/3:ℝ) ≤ Real.log (3/2) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2/3)
    rw [show (2/3:ℝ) = (3/2)⁻¹ by norm_num,Real.log_inv] at h
    linarith only [h]
  have depth := fullDepth_lower root
  have b := mul_le_mul_of_nonneg_left ln (Nat.cast_nonneg (α:=ℝ) (fullDepth t))
  unfold fullCutoff
  rw [Real.exp_le_exp]
  change Real.exp (Real.sqrt t/80000000) ≤ (3/2:ℝ)^(fullDepth t)*A0/2
  rw [mul_div_assoc,← Real.exp_log (by norm_num : (0:ℝ) < 3/2),← Real.exp_nat_mul,
    ← Real.exp_log A0p,← Real.exp_add,Real.exp_le_exp]
  linarith only [depth,b,Real.log_nonneg base,Real.sqrt_nonneg t]

end ImbrieModel.Multiscale.LogPower
