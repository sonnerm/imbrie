import imbrie.QADual
import imbrie.QPConstExGeom

/-! # Paying for the displacement of the principal anchor -/
set_option autoImplicit false
noncomputable section
open QPConstEx

namespace QAShell
variable {ε W : ℝ} {n j : ℕ}

theorem clocks (j : ℕ) :
    7/4 * (aT (j+1) : ℝ) ≤ aT (j+1+1) := by
  have h : 7 * aT (j+1) ≤ 4 * aT (j+1+1) := by
    have := aT_ge j
    rw [aT_succ_succ]
    omega
  have hr := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hr
  linarith

theorem cut_toll (he : 0 < ε) (hu : ε ≤ 1) (hx : ε^κT ≤ 1/2) (j : ℕ) :
    ε^((aT (j+1):ℝ)/50) ≤ QAGauge.Triangle.toll j / 32 := by
  have hh : j + 9 ≤ aT (j+1) := by have := aT_ge_lin (j+1); omega
  have hg := Nat.cast_le (α := ℝ) |>.mpr hh
  push_cast at hg
  calc
    _ ≤ ε ^ (κT * ((j+9:ℕ):ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_ge he hu
      unfold κT
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) j]
    _ = (ε^κT)^(j+9) := Real.rpow_mul_natCast he.le _ _
    _ ≤ (1/2:ℝ)^(j+9) := pow_le_pow_left₀ (by positivity) hx _
    _ = _ := by unfold QAGauge.Triangle.toll; rw [pow_add]; ring

theorem clock_pay (he : 0 < ε) (hu : ε ≤ 1) (hx : ε^κT ≤ 1/2)
    (hW : 0 ≤ W) (hn : n ≤ 2 * aT (j+1)) :
    QADual.reserve W ε j * ε^(-(n:ℝ)/20) * ε^(-(157*(37/10000)*(aT (j+1):ℝ))) ≤
      QAGauge.Triangle.toll j * (QADual.reserve W ε (j+1)/4) / 8 := by
  have hg := Nat.cast_le (α := ℝ) |>.mpr hn
  push_cast at hg
  unfold QADual.reserve
  calc
    _ = W * ε^(-(aT (j+1):ℝ) + (-(n:ℝ)/20) + (-(157*(37/10000)*(aT (j+1):ℝ)))) := by
      rw [Real.rpow_add he,Real.rpow_add he]; ring
    _ ≤ W * ε^(-(aT (j+1+1):ℝ) + (aT (j+1):ℝ)/50) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge he hu
        (by linarith [clocks j,Nat.cast_nonneg (α := ℝ) (aT (j+1))])) hW
    _ = W * ε^(-(aT (j+1+1):ℝ)) * ε^((aT (j+1):ℝ)/50) := by
      rw [Real.rpow_add he, mul_assoc]
    _ ≤ W * ε^(-(aT (j+1+1):ℝ)) * (QAGauge.Triangle.toll j / 32) :=
      mul_le_mul_of_nonneg_left (cut_toll he hu hx j) (by positivity)
    _ = _ := by ring

end QAShell
