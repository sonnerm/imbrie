import imbrie.QPBXHist
import imbrie.QPConstExGeom

/-! Binary-digit bound for a shell's local diameter in terms of the creation clock scale. -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QAEncoder.Digits

private theorem scale_bits (k : ℕ) : QPT2Cat.nbits (569 * QPConstEx.aT (k+1)) ≤ k + 15 := by
  apply QPT2Cat.nbits_le_of_lt_pow
  induction k with
  | zero => norm_num [QPConstEx.aT_one]
  | succ k ih =>
    rw [show Nat.succ k + 15 = k + 15 + 1 by omega, pow_succ]
    have := (QPConstEx.aT_ratio_nat (k+1)).2
    omega

theorem scaled_width {D w : ℕ} (k : ℕ)
    (hd : 19 * D ≤ 10797 * w) (hw : 19 * QPConstEx.aT (k+1) ≤ 20 * w) :
    (QPT2Cat.nbits D : ℝ) ≤ ((20+2*k : ℝ) / QPConstEx.aT (k+1)) * w := by
  have ha := QPConstEx.aT_ge k
  have hs : (0 : ℝ) < QPConstEx.aT (k+1) := by exact_mod_cast QPConstEx.aT_pos _
  have hb := QPBX.nbits_le_add_div D (569 * QPConstEx.aT (k+1)) (by omega)
  have hc : (D : ℝ) ≤ 569 * w := by exact_mod_cast (show D ≤ 569 * w by omega)
  have hg : (19 : ℝ) * QPConstEx.aT (k+1) ≤ 20 * w := by exact_mod_cast hw
  have hr : (QPT2Cat.nbits (569 * QPConstEx.aT (k+1)) : ℝ) ≤ k + 15 := by exact_mod_cast scale_bits k
  push_cast at hb
  have he : (D : ℝ) / (569 * QPConstEx.aT (k+1)) ≤ w / (QPConstEx.aT (k+1) : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hs).mpr
    linarith only [mul_le_mul_of_nonneg_right hc hs.le]
  apply le_trans hb
  apply le_trans (add_le_add hr he)
  rw [div_mul_eq_mul_div, ← le_sub_iff_add_le, ← sub_div, le_div_iff₀ hs]
  linarith only [hg, mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) k),
    Nat.cast_nonneg (α := ℝ) w, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) w)]

end QAEncoder.Digits
