import imbrie.QAGaugeGateReserve
import imbrie.QAGaugeGateStock

/-! # One grade of disorder pays for the gap and the local dimension -/

set_option autoImplicit false
noncomputable section
open scoped Classical NNReal
open ImbrieModel

namespace QAProtected.Prices

variable {L m n : ℕ} {K : Finset (Fin L)}
  {κ : Type} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
  {ε W u g b d : ℝ} {ρ : ℝ≥0}


theorem gap_cost (hε : 0 < ε) (hu : ε ≤ 1) (hp : ε ≤ QPConstEx.ePre ρ)
    (hm : 1 ≤ m) (hk : K.card ≤ 216 * m + 1) (hn : n ≤ m)
    (hg : QPConstEx.τT ρ * ε^(QPConstEx.κBT * (n:ℝ)) / 2 ≤ g) :
    4 / 2 * Real.sqrt (Fintype.card (BHFibers.Inside K)) * ε^m ≤ g := by
  refine le_trans ?_ ((QAGauge.Triangle.reserve hε hu hp hm hk hn).trans hg)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [I1WRun.card_inside]
  push_cast
  have h1 : (1:ℝ) ≤ 2^K.card := one_le_pow₀ (by norm_num)
  have h2 : Real.sqrt (2^K.card) ≤ (2:ℝ)^K.card :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one.trans h1, le_self_pow₀ h1 two_ne_zero⟩
  exact mul_le_mul (by norm_num) (h2.trans (le_self_pow₀ h1 (by decide))) (by positivity) (by norm_num)

theorem inverse_paid (hε : 0 < ε) (hu : ε ≤ 1) (hp : ε ≤ QPConstEx.ePre ρ)
    (hm : 1 ≤ m) (hk : K.card ≤ 216 * m + 1) (hn : n ≤ m)
    (hg : QPConstEx.τT ρ * ε^(QPConstEx.κBT * (n:ℝ)) / 2 ≤ g) (hb : 0 ≤ b)
    (hd : d ≤ 4 / 2 * Real.sqrt (Fintype.card (BHFibers.Inside K)) * b / g) :
    (QPConstEx.PT ε).Γ ^ m * d ≤ (ε ^ (160:ℝ)) ^ m * b := by
  have ht := QPConstEx.τT_pos ρ
  have hg' : 0 < g := lt_of_lt_of_le (by positivity) hg
  have he : (QPConstEx.PT ε).Γ = ε * ε ^ (160:ℝ) := by
    change ε ^ ((162:ℝ)-1) = _
    rw [show (162:ℝ)-1 = 160+1 by norm_num,Real.rpow_add_one hε.ne',mul_comm]
  rw [he,mul_comm ε (ε ^ (160:ℝ)),mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hg').2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gap_cost hε hu hp hm hk hn hg) hb)
  exact le_of_eq (by ring)

theorem stock_increase (hε : 0 < ε) (hu : ε ≤ 1) (hW : 0 ≤ W)
    (hd : ∀ c, 0 ≤ dv c) (hn : n ≤ m) :
    QAGauge.Triangle.flat W ε u S φ dv n K ≤ QAGauge.Triangle.flat W ε u S φ dv m K := by
  have h0 : 0 ≤ QAGauge.rawFactor QPConstEx.CresT := by
    unfold QAGauge.rawFactor; linarith [QPConstEx.CresT_ge_two]
  have h : QAGauge.Triangle.stockBound ε n ≤ QAGauge.Triangle.stockBound ε m :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε hu
      (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) zero_le_one))) h0
  have h1 : 0 ≤ QAGauge.Triangle.stockBound ε n := mul_nonneg h0 (Real.rpow_nonneg hε.le _)
  refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ (hd c)
  unfold QPS2.env
  rw [abs_of_nonneg h1,abs_of_nonneg (h1.trans h)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hW) (by positivity)

end QAProtected.Prices
