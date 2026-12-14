import imbrie.QAEncoderWidth
import imbrie.QAGaugeWeightLow
import imbrie.QAGaugeWindowBump
import imbrie.QAShellClock
import imbrie.QAShellSmall

/-! # A fraction of the gap between consecutive clocks pays all local prefactors -/

set_option autoImplicit false
noncomputable section
open scoped Classical NNReal
open ImbrieModel QAShell

namespace QAGauge.Budget

variable {L j n : ℕ} {V : Finset (Fin L)} {ρ : ℝ≥0} {ε W : ℝ}

def discount (ε : ℝ) (n : ℕ) := ε ^ (-(n:ℝ)/20)
def Constants (ε : ℝ) : Prop :=
  ε * max (PZ.c0 Birth.Stage.Cutoff.witness)
    (bumpPrice (AHMultiplier.residualBump Birth.Stage.Cutoff.witness)) ≤ 1

theorem one_discount (h : Tiny ε) (n : ℕ) : 1 ≤ discount ε n :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos h.pos h.one
    (by linarith only [Nat.cast_nonneg (α := ℝ) n])

theorem discount_pow (he : 0 < ε) (n : ℕ) :
    discount ε n ^ 4 = ε ^ (-(n:ℝ)/5) := by
  unfold discount
  rw [←Real.rpow_mul_natCast he.le]
  congr 1
  push_cast
  ring

theorem anchor_step (h : Tiny ε) (hw : 0 ≤ W)
    (hg : QPConstEx.aT (j+1) ≤ n) (hn : n ≤ 2 * QPConstEx.aT (j+1)) :
    QADual.reserve W ε j * ε ^ (-(n:ℝ)/5) ≤ QADual.reserve W ε (j+1)/4 := by
  have he := h.pos
  have h1 : 4 ≤ ε ^ (-(1:ℝ)) :=
    h.const (by linarith only [moments_pos]) (by norm_num [QPConstEx.κT])
  have ha : (40:ℝ) ≤ n := by exact_mod_cast (QPConstEx.aT_ge j).trans hg
  have hb : (n:ℝ) ≤ 2 * QPConstEx.aT (j+1) := by exact_mod_cast hn
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  unfold QADual.reserve
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [mul_assoc W,mul_assoc W,←Real.rpow_add he,←Real.rpow_add he]
  exact mul_le_mul_of_nonneg_left (h.power (by linarith only [ha,hb,clocks j])) hw

theorem discount_big (h : Tiny ε) (hn : 40 ≤ n) :
    (10:ℝ)^24 * ε⁻¹ * (1 + (n:ℝ))^3 ≤ discount ε n := by
  have he := h.pos
  have h1 : (10:ℝ)^12 ≤ ε ^ (-QPConstEx.κT) :=
    h.const (by linarith only [moments_pos]) le_rfl
  have h2 : 1 + (n:ℝ) ≤ (ε^(-QPConstEx.κT))^n := by
    refine le_trans (b := (2:ℝ)^n) ?_ (pow_le_pow_left₀ (by norm_num)
      ((by norm_num : (2:ℝ) ≤ 10^12).trans h1) _)
    rw [add_comm]
    exact_mod_cast I1G1Aux.succ_le_two_pow n
  rw [show (10:ℝ)^24 = (10^12)^2 by norm_num]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h1 2)
    (by positivity)) (pow_le_pow_left₀ (by positivity) h2 3) (by positivity) (by positivity)) ?_
  rw [← Real.rpow_mul_natCast he.le,← Real.rpow_neg_one,
    ← Real.rpow_mul_natCast he.le,← Real.rpow_mul_natCast he.le,← Real.rpow_add he,← Real.rpow_add he]
  apply h.power
  unfold QPConstEx.κT
  push_cast
  linarith only [show (40:ℝ) ≤ n by exact_mod_cast hn]

theorem discount_ref (h : Tiny ε) (hn : 40 ≤ n) :
    1000000 * (1 + (n:ℝ))^2 ≤ discount ε n := by
  have he := h.pos
  have h1 : 1 ≤ ε⁻¹ := (one_le_inv₀ he).2 h.one
  refine le_trans ?_ (discount_big h hn)
  exact mul_le_mul ((by norm_num : (1000000:ℝ) ≤ 10^24).trans
    (le_mul_of_one_le_right (by positivity) h1)) (pow_le_pow_right₀ (by simp) (by decide : 2 ≤ 3))
    (by positivity) (by positivity)

theorem discount_tilt (h : Tiny ε) (hn : 40 ≤ n) (hj : j ≤ n)
    (hc : V.card ≤ 3456*n) :
    2 * ((5 * j + 4) * V.card * lowFactor (4/ε) V) ≤ discount ε n := by
  have he := h.pos
  have h1 : 5 * (j:ℝ) + 4 ≤ 5 * (1 + (n:ℝ)) := by linarith only [show (j:ℝ) ≤ n by exact_mod_cast hj]
  have h2 : (V.card:ℝ) ≤ 3456 * (1 + (n:ℝ)) := by
    linarith only [show (V.card:ℝ) ≤ 3456*n by exact_mod_cast hc]
  refine le_trans ?_ (discount_big h hn)
  unfold lowFactor
  calc
    _ ≤ 2 * ((5 * (1 + (n:ℝ))) * (3456 * (1 + (n:ℝ))) *
        (4/ε * ((3456 * (1 + (n:ℝ))) * 2400000000))) := by gcongr
    _ = 1146617856000000000 * ε⁻¹ * (1 + (n:ℝ))^3 := by ring
    _ ≤ _ := by gcongr; norm_num

theorem discount_width (h : Tiny ε) (hn : 40 ≤ n) (hp : ε ≤ QPConstEx.ePre ρ) :
    inverseWidth ρ ε n ≤ discount ε n := by
  have he := h.pos
  have h1 : ε ≤ QPConstEx.τT ρ := by
    have h2 := Triangle.small_charge he hp
    have h3 : ε ≤ ε ^ (1/2:ℝ) := by
      simpa only [Real.rpow_one] using h.power (by norm_num : (1/2:ℝ) ≤ 1)
    exact (h3.trans (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))))).trans h2
  unfold inverseWidth
  refine (inv_le_inv₀ (mul_pos (QPConstEx.τT_pos _) (by positivity)) (mul_pos he (by positivity))).2
    (mul_le_mul_of_nonneg_right h1 (by positivity)) |>.trans ?_
  nth_rw 1 [← Real.rpow_one ε]
  rw [← Real.rpow_add he,← Real.rpow_neg he.le]
  apply h.power
  unfold QPConstEx.κT
  linarith only [show (40:ℝ) ≤ n by exact_mod_cast hn]

end QAGauge.Budget
