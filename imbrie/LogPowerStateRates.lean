import imbrie.LogPowerTransport
import imbrie.FrozenEpochRunBounds

/-! # Deterministic room for each physical epoch -/

noncomputable section
open Filter
namespace ImbrieModel.Multiscale.LogPower

open LogCubedEpochRates FrozenEpoch

/-- The diagonal bank includes the bare nearest-neighbor interaction. -/
def inheritedCollar (t : ℝ) : ℕ → ℕ
  | 0 => max 2 (LogSquaredSchedule.width ⌊t/2000000⌋₊)
  | k+1 => width (exponent k t)

/-- The reserve bank starts at the bare cutoff. Subsequent cutoffs will
dominate both the inherited collar and this reserve radius. -/
def inheritedReserve (t : ℝ) : ℕ → ℕ
  | 0 => LogSquaredSchedule.width ⌊t/2000000⌋₊
  | k+1 => width (exponent k t)

theorem reserve_le_collar (t : ℝ) (k : ℕ) :
    inheritedReserve t k ≤ inheritedCollar t k := by
  cases k with
  | zero => exact le_max_right _ _
  | succ _ => exact le_rfl

/-- The preceding cutoff, the weighted inverse-gap price and the transport
slot count all fit eventually for each fixed number of epochs. -/
theorem eventually_physical_room (k : ℕ) : ∀ᶠ t : ℝ in atTop,
    Room (exponent k t) (initialWeight k t) (inheritedCollar t k) ∧
    (inheritedCollar t k : ℝ) ≤ exponent k t/64 ∧
    max (inheritedCollar t k) (width (exponent k t)) = inheritedCollar t (k+1) ∧
    max (inheritedReserve t k) (width (exponent k t)) = inheritedReserve t (k+1) ∧
    ∀ j, 2*generatorMass (exponent k t) j ≤ 1/((transportSlots k (initialWeight k t):ℝ)+1) := by
  obtain ⟨cpos,vpos⟩ := coefficients_pos k
  filter_upwards [eventually_epoch_room k,eventually_transport_slots k,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((coefficients k).2/(coefficients k).1)] with t rates slots ht ratio
  have hratio : (coefficients k).2 ≤ (coefficients k).1*t := by
    simpa only [mul_comm] using (div_le_iff₀ cpos).mp ratio
  have hp : (1:ℝ) ≤ t^k := one_le_pow₀ ht
  have target : initialWeight k t ≤ exponent k t := by
    change (coefficients k).2*t ≤ (coefficients k).1*t^(k+2)
    rw [pow_add,pow_two]
    have ht₀ : 0 ≤ t := zero_le_one.trans ht
    calc
      _ ≤ ((coefficients k).1*t)*t := mul_le_mul_of_nonneg_right hratio ht₀
      _ = (coefficients k).1*(t*t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (mul_nonneg ht₀ ht₀) hp) cpos.le
  have normalized : 288 ≤ exponent k t ∧ 2048 ≤ initialWeight k t ∧
      (inheritedCollar t k:ℝ) ≤ exponent k t/64 ∧
      2*initialWeight k t*(inheritedCollar t k:ℝ) ≤ exponent k t/16 ∧
      4*(2*(inheritedCollar t k:ℝ)+1) ≤ Real.exp (exponent k t/16) := by
    cases k <;> exact rates
  obtain ⟨cold,warm,size,collar,centers⟩ := normalized
  have fits : inheritedCollar t k ≤ width (exponent k t) :=
    Nat.cast_le.mp (size.trans (width_bounds (by linarith only [cold])).1)
  exact ⟨⟨cold,by linarith only [warm],target,collar,centers⟩,size,
    max_eq_right fits,max_eq_right ((reserve_le_collar t k).trans fits),slots⟩

end ImbrieModel.Multiscale.LogPower
