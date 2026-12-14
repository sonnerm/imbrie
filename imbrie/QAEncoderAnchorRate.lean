import imbrie.QAEncoderDigitRate

/-! Charge the logarithms of both passes, including the inherited
seed cursor at each intervening word. The shell and word allowances
are consumed successively within one clock. -/

set_option autoImplicit false
noncomputable section

namespace QAEncoder.Anchors

def unit (k : ℕ) : ℕ := QPConstEx.aT (k+1)
theorem unit_pos (k : ℕ) : (0 : ℝ) < unit k := by exact_mod_cast QPConstEx.aT_pos (k+1)

theorem unit_bits (k : ℕ) : QPT2Cat.nbits (unit k) ≤ k+6 := by
  apply QPT2Cat.nbits_le_of_lt_pow
  unfold unit
  induction k with
  | zero => norm_num [QPConstEx.aT_one]
  | succ k ih =>
    rw [show Nat.succ k + 6 = k+6+1 by omega,pow_succ]
    have := (QPConstEx.aT_ratio_nat (k+1)).2
    omega

def rate (k : ℕ) : ℝ := 512 - (19600 + 2000*k + 100*k^2) / unit k
def middle (k : ℕ) : ℝ := rate k + (4800 + 400*k + 36*k^2) / unit k

theorem rate_mid (k : ℕ) : rate k ≤ middle k := le_add_of_nonneg_right (by positivity)

theorem middle_next (k : ℕ) : middle k + 1314 / unit k ≤ rate (k+1) := by
  have ha := unit_pos k
  have hb := unit_pos (k+1)
  have hl : (17 / 10 : ℝ) * unit k ≤ unit (k+1) := (QPConstEx.aT_ratio (k+1)).1
  unfold middle rate
  push_cast
  have he : (19600 + 2000*((k:ℝ)+1) + 100*((k:ℝ)+1)^2) / unit (k+1) ≤
      (13486 + 1600*(k:ℝ) + 64*(k:ℝ)^2) / unit k := by
    apply (div_le_div_iff₀ hb ha).mpr
    have hh := mul_le_mul_of_nonneg_left hl
      (show (0:ℝ) ≤ 13486+1600*k+64*k^2 from by positivity)
    nlinarith only [hh, ha, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ha.le,
      mul_nonneg (sq_nonneg (k : ℝ)) ha.le]
  have hid : (19600 + 2000*(k : ℝ) + 100*(k:ℝ)^2) / unit k =
      (13486 + 1600*(k:ℝ) + 64*(k:ℝ)^2) / unit k +
      (4800 + 400*(k:ℝ) + 36*(k:ℝ)^2) / unit k + 1314 / unit k := by
    rw [← add_div, ← add_div]
    ring
  linarith only [hid,he]

theorem middle_le (k : ℕ) : middle k ≤ rate (k+1) :=
  le_trans (le_add_of_nonneg_right (by positivity)) (middle_next k)

theorem monotone_step (k : ℕ) : rate k ≤ rate (k+1) := (rate_mid k).trans (middle_le k)

theorem rate_nonneg (k : ℕ) : 0 ≤ rate k := by
  induction k with
  | zero => norm_num [rate,unit,QPConstEx.aT_one]
  | succ k ih => exact ih.trans (monotone_step k)

theorem shell_rate (k : ℕ) {D w : ℕ} (hd : 19 * D ≤ 10797 * w)
    (hw : 19 * QPConstEx.aT (k+1) ≤ 20 * w) :
    (18*(k : ℝ)+6) * QPT2Cat.nbits D + 4*(k+6) + 8 * D / unit k ≤
      (middle k - rate k) * w := by
  have hu := unit_pos k
  have hd' : (D : ℝ) ≤ 569*w := by exact_mod_cast (show D ≤ 569*w by omega)
  have hw' : (unit k : ℝ) ≤ 2*w := by unfold unit; exact_mod_cast (show QPConstEx.aT (k+1) ≤ 2*w by omega)
  have hb : (QPT2Cat.nbits D : ℝ) ≤ ((20 + 2*k : ℝ) / unit k) * w := Digits.scaled_width k hd hw
  apply le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb
    (show (0 : ℝ) ≤ 18*k+6 from by positivity)) le_rfl) le_rfl)
  rw [middle, add_sub_cancel_left]
  field_simp
  nlinarith only [hd',hw',Nat.cast_nonneg (α := ℝ) w,
    mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (α := ℝ) k),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) w)]

end QAEncoder.Anchors
