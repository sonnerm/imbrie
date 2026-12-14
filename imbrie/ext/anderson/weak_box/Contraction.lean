import Mathlib

/-! Finite-distance part of the open-box eigenfunction-correlator estimate. -/
namespace AndersonTransfer

/-- Group the operators into pairs. Both exterior vectors may depend on energy. -/
theorem iterate_norm_le {V : Type*} [SeminormedAddCommGroup V]
    (T : V → V) (κ : ℝ) (hκ : 0 ≤ κ)
    (one : ∀ v, ‖T v‖ ≤ ‖v‖) (two : ∀ v, ‖T (T v)‖ ≤ κ * ‖v‖)
    (n : ℕ) (v : V) : ‖T^[n] v‖ ≤ κ ^ (n / 2) * ‖v‖ := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using one v
  | more n ih _ =>
    have hn : (n+2)/2 = n/2+1 := by omega
    rw [hn, pow_succ, Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc
      ‖T (T (T^[n] v))‖ ≤ κ * ‖T^[n] v‖ := two _
      _ ≤ κ * (κ ^ (n / 2) * ‖v‖) := mul_le_mul_of_nonneg_left ih hκ
      _ = _ := by ring

/-- For distance n+1, the missing exterior step costs at most one inverse κ. -/
theorem rate_conversion (κ : ℝ) (hpos : 0 < κ) (hle : κ ≤ 1) (n : ℕ) :
    κ ^ (n / 2) ≤ κ⁻¹ * (Real.sqrt κ) ^ (n + 1) := by
  have hs : 0 < Real.sqrt κ := Real.sqrt_pos.2 hpos
  have hs1 : Real.sqrt κ ≤ 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by simpa using hle⟩
  have hp : κ = (Real.sqrt κ)^2 := (Real.sq_sqrt hpos.le).symm
  have hi : n + 1 ≤ 2 * (n / 2) + 2 := by omega
  rw [mul_comm κ⁻¹, ← div_eq_mul_inv, le_div_iff₀ hpos]
  calc
    κ ^ (n / 2) * κ = (Real.sqrt κ) ^ (2 * (n / 2) + 2) := by
      conv_lhs => rw [hp]
      rw [pow_add, pow_mul]
    _ ≤ (Real.sqrt κ) ^ (n + 1) := pow_le_pow_of_le_one hs.le hs1 hi

/-- The numerical estimate after the high-frequency/low-frequency split.
The first disjunct represents damping in the first convolution. The second
uses an upper bound on the low-frequency mass before the second convolution. -/
theorem two_band_bound (u m v : ℝ) (hu : 0 ≤ u) (hm : 0 ≤ m)
    (hm' : m ≤ 1 - u / 8)
    (h : v ≤ 1 - (1 - m^2) / 4 ∨
      v ≤ m^2 + (1 - m^2) * (3 / 4 : ℝ)^2) : v ≤ 1 - u / 32 := by
  have h1 : m ≤ 1 := by linarith
  have hs : m^2 ≤ m := by nlinarith [mul_nonneg hm (sub_nonneg.mpr h1)]
  rcases h with h | h <;> nlinarith

end AndersonTransfer
