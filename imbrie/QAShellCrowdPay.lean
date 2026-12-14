import imbrie.QAShellSmall
import imbrie.QADual

/-! # Absolute budget for a crowded principal and at most two connectors -/
set_option autoImplicit false
noncomputable section
open ImbrieModel

namespace QAShell
variable {n j q m : ℕ} {ε Z : ℝ}

def partner (ε : ℝ) (n : ℕ) := ε ^ (-(11/10)*(n:ℝ))

theorem Tiny.partner_one (h : Tiny ε) (k : ℕ) : 1 ≤ partner ε k :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos h.pos h.one
    (by linarith [Nat.cast_nonneg (α := ℝ) k])

theorem Tiny.partner_pay (h : Tiny ε) (hn : QPConstEx.aT (j+1) ≤ n) :
    1 + QADual.reserve (4/ε) ε j * ε ^ (-(n:ℝ)/100) ≤ partner ε n := by
  have he := h.pos
  have h0 := (Nat.cast_le (α := ℝ)).mpr hn
  have hn4 : (40:ℝ) ≤ n := by exact_mod_cast (QPConstEx.aT_ge j).trans hn
  have h8 := h.const (by linarith [moments_pos] : (8:ℝ) ≤ 10^12 * (1+moments))
    (by unfold QPConstEx.κT; norm_num : QPConstEx.κT ≤ 1)
  have hε : 1 ≤ QADual.reserve (4/ε) ε j * ε ^ (-(n:ℝ)/100) := by
    have h₁ : 1 ≤ (4:ℝ) / ε := by rw [le_div_iff₀ he]; linarith [h.one]
    exact one_le_mul_of_one_le_of_one_le
      (h₁.trans (QADual.reserve_ge (by positivity) he h.one j))
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos he h.one (by linarith))
  refine le_trans (show 1 + QADual.reserve (4/ε) ε j * ε ^ (-(n:ℝ)/100) ≤
      2 * (QADual.reserve (4/ε) ε j * ε ^ (-(n:ℝ)/100)) by linarith) ?_
  unfold QADual.reserve partner
  calc
    _ = 8 * ε ^ (-(1:ℝ)) * ε ^ (-(QPConstEx.aT (j+1):ℝ)) * ε ^ (-(n:ℝ)/100) := by
      rw [Real.rpow_neg he.le (1:ℝ),Real.rpow_one]; ring
    _ ≤ ε ^ (-(1:ℝ)) * ε ^ (-(1:ℝ)) * ε ^ (-(QPConstEx.aT (j+1):ℝ)) * ε ^ (-(n:ℝ)/100) := by
      gcongr
    _ ≤ _ := by
      rw [← Real.rpow_add he,← Real.rpow_add he,← Real.rpow_add he]
      exact h.power (by linarith)

theorem Tiny.crowd_pay (h : Tiny ε) (hn : 1 ≤ n) (hm : m ≤ 3)
    (hq : (q:ℝ) ≤ 39/40 * n) (hz : 0 ≤ Z) (hR : Z ≤ ε ^ (-(n:ℝ)/20000)) :
    4096 * PZ.Ksh Birth.Stage.Cutoff.witness * Z * partner ε n ^ m *
      ε ^ (157*(n:ℝ)) ≤ QPConstEx.δT ^ (n-q) * ε ^ (157*(q:ℝ)) := by
  have he := h.pos
  have h₀ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc : 4096 * PZ.Ksh Birth.Stage.Cutoff.witness ≤ ε ^ (-((n:ℝ)/100)) := by
    apply h.const
    · unfold moments
      linarith [PZ.Ksh_nonneg Birth.Stage.Cutoff.witness,PZ.c3_nonneg Birth.Stage.Cutoff.witness]
    · unfold QPConstEx.κT; linarith
  have hp := pow_le_pow_right₀ (h.partner_one n) hm
  have hr : 0 ≤ partner ε n := zero_le_one.trans (h.partner_one n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.aux_power (q := q) hn) (by positivity))
  calc
    _ ≤ ε ^ (-((n:ℝ)/100)) * ε ^ (-(n:ℝ)/20000) * partner ε n ^ 3 * ε ^ (157*(n:ℝ)) := by
      gcongr
    _ ≤ _ := by
      unfold partner
      rw [← Real.rpow_mul_natCast he.le,← Real.rpow_add he,← Real.rpow_add he,
        ← Real.rpow_add he,← Real.rpow_add he]
      apply h.power
      push_cast
      linarith

end QAShell
