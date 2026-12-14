import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Explicit rates in the physical small-coupling range -/

set_option autoImplicit false
noncomputable section

namespace QAJet

theorem regime {ε τ G : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (ht : τ ≤ 1) (hG : 1 ≤ G)
    (hpre : ε ≤ (τ / (8 * G ^ 40)) ^ 2) :
    ε ≤ 1/64 ∧ 8 * ε ≤ τ ∧ ε * G ^ 80 ≤ 1 := by
  have hg : 0 < G := one_pos.trans_le hG
  have hg' := one_le_pow₀ hG (n := 40)
  have h8 : 0 < 8 * G ^ 40 := by positivity
  have hu : τ / (8 * G ^ 40) ≤ 1/8 :=
    (div_le_iff₀ h8).mpr (by linarith)
  have hh : ε ≤ 1/64 :=
    hpre.trans ((pow_le_pow_left₀ (by positivity) hu 2).trans (by norm_num))
  have h1 : ε ≤ τ / (8 * G ^ 40) :=
    hpre.trans (pow_le_of_le_one (by positivity) (hu.trans (by norm_num)) (by norm_num))
  refine ⟨hh, ?_, ?_⟩
  · have := (le_div_iff₀ h8).mp h1
    linarith [mul_le_mul_of_nonneg_left hg' hε.le]
  · calc
      _ ≤ (τ / (8 * G ^ 40)) ^ 2 * G ^ 80 := mul_le_mul_of_nonneg_right hpre (by positivity)
      _ = τ ^ 2 / 64 := by field_simp; ring
      _ ≤ 1 := by linarith [pow_le_one₀ hτ.le ht (n := 2)]

end QAJet
