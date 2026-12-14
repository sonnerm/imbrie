import imbrie.QAGaugeGateStock

/-! # Paying a short split on an interval

The scalar reserve left after the local spectral estimate absorbs the
diameter of a seed and the stock of its historical and current tables.
-/

set_option autoImplicit false
noncomputable section

namespace QAGauge.Triangle

variable {L n j : ℕ} {U : Finset (Fin L)} {s : Fin L} {ε Wc u C δ : ℝ}

def FitsSlope (u : ℝ) (n : ℕ) (φ : Fin L → ℝ) (U : Finset (Fin L)) (s : Fin L) : Prop :=
  u * max (n : ℝ) (φ s) ≤ 158 * n + u * max 0 (QRS4C.sFloor φ U)

def stockFee (C Wc ε : ℝ) (n : ℕ) : ℝ :=
  366 * n * (1 + 4 * C) * Wc * rawFactor QPConstEx.CresT * ε ^ n

theorem stockFee_item {ψ : Fin L → ℝ} (hε : 0 < ε) (hu : ε ≤ 1)
    (hC : 0 ≤ C) (hW : 0 ≤ Wc) (hb : stockFee C Wc ε n ≤ δ) (hf : FitsSlope u n ψ U s) :
    366 * (n : ℝ) * (1 + 4 * C) * (ε ^ (160:ℝ)) ^ n *
      QPS2.env Wc ε u (stockBound ε n) 0 0 (QRS4C.sFloor ψ U) ≤ QPS2.env δ ε u 1 n 0 (ψ s) := by
  have h0 : 0 ≤ rawFactor QPConstEx.CresT := by unfold rawFactor; linarith [QPConstEx.CresT_ge_two]
  have h1 : 0 ≤ stockBound ε n := mul_nonneg h0 (Real.rpow_nonneg hε.le _)
  have ha : (n:ℝ) + u * max (n:ℝ) (ψ s) ≤
      (160 * (n:ℝ) + -(1 * (n:ℝ))) + u * max 0 (QRS4C.sFloor ψ U) := by
    unfold FitsSlope at hf
    linarith only [hf]
  have hpow := Real.rpow_le_rpow_of_exponent_ge hε hu ha
  rw [Real.rpow_add hε,Real.rpow_add hε,Real.rpow_add hε,Real.rpow_mul_natCast hε.le,
    Real.rpow_natCast] at hpow
  unfold QPS2.env
  rw [abs_of_nonneg h1,abs_one,mul_one,Nat.cast_zero,max_self,max_eq_left (Nat.cast_nonneg n)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hε.le _))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ 366 * (n:ℝ) * (1 + 4*C) * Wc * rawFactor QPConstEx.CresT by positivity)).trans_eq ?_)
  · unfold stockBound
    exact le_of_eq (by ring)
  · unfold stockFee
    ring

theorem stockFee_decay (hε : 0 < ε) (hu : ε ≤ 1 / 4)
    (hC : 0 ≤ C) (hW : 0 ≤ Wc) (hn : j < n) :
    stockFee C Wc ε n ≤
      366 * (1 + 4 * C) * Wc * rawFactor QPConstEx.CresT * (2*ε)^(j+1) := by
  have h0 : 0 ≤ rawFactor QPConstEx.CresT := by unfold rawFactor; linarith [QPConstEx.CresT_ge_two]
  have h1 : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h2 : (n:ℝ) * ε^n ≤ (2*ε)^(j+1) :=
    (mul_le_mul_of_nonneg_right h1 (pow_nonneg hε.le n)).trans
      ((mul_pow (2:ℝ) ε n).symm.le.trans (pow_le_pow_of_le_one (by positivity) (by linarith) hn))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
  exact le_of_eq (by unfold stockFee; ring)

end QAGauge.Triangle
