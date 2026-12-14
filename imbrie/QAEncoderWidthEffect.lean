import imbrie.QAEncoderWidth
import imbrie.QAShellEffect
import imbrie.QAShellTiny

/-! # The actual radial floor pays all five inverse powers -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAShell

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
    {L n m t : ℕ} {κ : Type} {W ε : ℝ} {s : Fin L}
    {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ

theorem inverseWidth_five (hγ : (F₀).InRange γ) (hn : 1 ≤ n) (hm : m ≤ 5) :
    inverseWidth P.densityBound ε₀ n ^ m ≤ ε₀ ^ (-((n:ℝ)/20000)) := by
  have hε := QPConstEx.epsOf_pos hγ.1
  have hu := (QXFinal.eps_X hγ).2
  have ht := QPConstEx.τT_pos P.densityBound
  have h : inverseWidth P.densityBound ε₀ n ≤ ε₀ ^ (-(QPConstEx.κT + QPConstEx.κT * n)) := by
    rw [Real.rpow_neg hε.le,Real.rpow_add hε]
    unfold inverseWidth
    exact (inv_le_inv₀ (by positivity) (by positivity)).2
      (mul_le_mul_of_nonneg_right (root_tau hγ) (by positivity))
  refine (pow_le_pow_left₀ (by unfold inverseWidth; positivity) h m).trans ?_
  rw [← Real.rpow_mul_natCast hε.le]
  apply Real.rpow_le_rpow_of_exponent_ge hε hu
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h5 : (m:ℝ) ≤ 5 := by exact_mod_cast hm
  have hκ : 0 ≤ QPConstEx.κT + QPConstEx.κT * n := by unfold QPConstEx.κT; positivity
  have hmul : (QPConstEx.κT + QPConstEx.κT * n) * m ≤ (QPConstEx.κT + QPConstEx.κT * n) * 5 :=
    mul_le_mul_of_nonneg_left h5 hκ
  unfold QPConstEx.κT at hmul ⊢
  linarith

theorem localMove_effect (hW : 1 ≤ W) (he : 0 < ε) (hd : ∀ c, 0 ≤ dv c)
    (ht : 11/25 * (n:ℝ) ≤ t) :
    localMove S φ dv s n ≤ effect W ε S φ dv t s := by
  unfold localMove effect
  refine Finset.sum_le_sum fun c _ => ?_
  split
  · next h =>
      rw [max_eq_left (sub_nonpos.2 (h.trans ht)),mul_zero,Real.rpow_zero,mul_one]
      exact le_mul_of_one_le_left (hd c) hW
  exact mul_nonneg (by positivity) (hd c)

end QAShell
