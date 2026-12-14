import imbrie.QAGaugeWeightFee
import imbrie.QAGaugeWeightDiscount

/-! # A common scalar budget for the two residual estimates -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX

namespace QAGauge.Budget

variable {L n j : ℕ} {κ : Type} {W W' ε w : ℝ}
    {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {s : Fin L}
    {a da D r dr fee price target g k : ℝ} {P : Params}

theorem pay_nn (h : 0 ≤ W) (he : 0 ≤ ε) (hd : ∀ c, 0 ≤ dv c) :
    0 ≤ pay W ε 157 S φ dv w n s :=
  Finset.sum_nonneg fun c _ => mul_nonneg (QPS2.env_nonneg h he _ _ _ _) (hd c)

theorem pay_bound (he : 0 ≤ ε) (hd : ∀ c, 0 ≤ dv c) (hw : W ≤ W') (hf : 0 ≤ fee) :
    fee * pay W ε 157 S φ dv w n s ≤ pay W' ε 157 S φ dv (fee*w) n s := by
  unfold pay
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hd c)
  rw [QPS2.env,QPS2.env,abs_mul,abs_of_nonneg hf,←mul_assoc,←mul_assoc]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hf) (abs_nonneg w)
  exact mul_le_mul_of_nonneg_right (by linarith only [h]) (by positivity)

structure Room (fee D da price target : ℝ) : Prop where
  fee20 : 20 ≤ fee
  one : 1 ≤ D
  base : 0 ≤ da
  scale : D^4 * da = price
  money : fee * price ≤ target

theorem room (h : QAShell.Tiny ε) (hd : ∀ c, 0 ≤ dv c) (hc : P.Cres = QPConstEx.CresT)
    (hW : 0 ≤ W) (hg : QPConstEx.aT (j+1) ≤ n) (hn : n ≤ 2*QPConstEx.aT (j+1)) :
    Room (correctionFee P n) (discount ε n)
      (pay (QADual.reserve W ε j) ε 157 S φ dv w n s)
      (pay (QADual.reserve W ε j * ε ^ (-(n:ℝ)/5)) ε 157 S φ dv w n s)
      (pay (QADual.reserve W ε (j+1)/4) ε 157 S φ dv (correctionFee P n * w) n s) := by
  have hf : 20 ≤ correctionFee P n := by
    refine le_trans ?_ (fee_ge hc n)
    have h1 := one_le_pow₀ (show (1:ℝ) ≤ 1 + n by simp) (n := 5)
    linarith only [one_le_mul_of_one_le_of_one_le QPConstEx.KshS_ge_one h1]
  have he := h.pos
  refine ⟨hf,one_discount h n,pay_nn (hW.trans (QADual.reserve_ge hW he h.one _)) he.le hd,
    ?_,pay_bound he.le hd (anchor_step h hW hg hn) (by linarith)⟩
  unfold pay
  rw [discount_pow he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by unfold QPS2.env; ring

theorem Room.crowded (h : Room fee D da price target) :
    20 * D^4 * da ≤ target := by
  have h1 := h.one
  have hp : 0 ≤ price := h.scale ▸ mul_nonneg (by positivity) h.base
  rw [mul_assoc,h.scale]
  exact (mul_le_mul_of_nonneg_right h.fee20 hp).trans h.money

theorem Room.free (h : Room fee D da price target)
    (ha : 0 ≤ a) (_hr : 0 ≤ r) (_hg : 0 ≤ g) (hk : 0 ≤ k)
    (hf : 8 * g * r ≤ fee) (hk' : 8 * k ≤ fee) (hf' : 8 * k * r ≤ fee)
    (h1 : a * dr ≤ da) :
    2 * (k * a) * r ≤ fee * a ∧
    2 * (g * price) * r + 2 * (k * a) * dr ≤ target := by
  have h0 : 0 ≤ fee := by linarith only [h.fee20]
  have h2 : da ≤ price := (le_mul_of_one_le_left h.base (one_le_pow₀ h.one)).trans_eq h.scale
  have hp := h.base.trans h2
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hf' ha, mul_nonneg h0 ha]
  refine le_trans ?_ h.money
  linarith only [mul_le_mul_of_nonneg_right hf hp,mul_le_mul_of_nonneg_right hk' hp,
    mul_le_mul_of_nonneg_left (h1.trans h2) hk,mul_nonneg h0 hp]

end QAGauge.Budget
