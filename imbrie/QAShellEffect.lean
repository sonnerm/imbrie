import imbrie.QAGaugeGateStockAt

/-! # Variation around an anchor with the grade removed from its distance -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open QAGauge.Triangle

namespace QAShell
variable {L n p t : ℕ} {κ : Type} {W ε : ℝ}
  {S : Finset κ} {φ : κ → Fin L → ℝ} {dv ψ : κ → ℝ} {s : Fin L}

def effect (W ε : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    (t : ℕ) (s : Fin L) :=
  ∑ c ∈ S, W * ε ^ (157 * max 0 (φ c s - (t:ℝ))) * dv c

theorem effect_pos (hW : 0 ≤ W) (he : 0 < ε) (hd : ∀ c, 0 ≤ dv c) :
    0 ≤ effect W ε S φ dv t s :=
  Finset.sum_nonneg fun c _ => mul_nonneg (by positivity) (hd c)

theorem move_le (hW : 0 ≤ W) (he : 0 < ε) (hu : ε ≤ 1) (hd : ∀ c, 0 ≤ dv c)
    (w : ℝ) (h : ∀ c ∈ S, φ c s - t ≤ ψ c - p) :
    ∑ c ∈ S, QPS2.env W ε 157 w p 0 (ψ c) * dv c ≤
      |w| * ε ^ (157 * (p:ℝ)) * effect W ε S φ dv t s := by
  unfold effect
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hd c)
  have hm : (p:ℝ) + max 0 (φ c s - (t:ℝ)) ≤ max (max (p:ℝ) (0:ℕ)) (ψ c) := by
    rw [add_max,add_zero]
    exact max_le ((le_max_left _ _).trans (le_max_left _ _))
      ((by linarith [h c hc] : (p:ℝ) + (φ c s - (t:ℝ)) ≤ ψ c).trans (le_max_right _ _))
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge he hu (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 157)))
    (show 0 ≤ W * |w| by positivity)).trans_eq ?_
  rw [mul_add,Real.rpow_add he]
  ring

theorem stock_effect (hW : 0 ≤ W) (he : 0 < ε) (hu : ε ≤ 1) (hd : ∀ c, 0 ≤ dv c)
    (ht : 23/50 * (n:ℝ) ≤ t) :
    stockAt W ε 157 S φ dv n s ≤ |stockBound ε n| * effect W ε S φ dv t s := by
  unfold stockAt effect
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hd c)
  have hm : max 0 (φ c s - (t:ℝ)) ≤ max 0 (offset (φ c s) n) := by
    unfold offset
    split_ifs with h
    · rw [max_self]; exact max_le le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact max_le_max le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) n])
  unfold QPS2.env
  rw [Nat.cast_zero,max_self]
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge he hu (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 157)))
    (show 0 ≤ W * |stockBound ε n| by positivity)).trans_eq ?_
  ring

end QAShell
