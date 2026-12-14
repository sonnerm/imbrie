import imbrie.QAGaugeGateBudget
import imbrie.QAGaugeGateStock
import imbrie.QAShellSmall
import imbrie.QPConstExRule

/-! # Paying the energy variation out of two powers per seed grade -/
set_option autoImplicit false
noncomputable section
open QPConstEx QAGauge.Triangle

namespace QAShell
variable {ε E M : ℝ} {j n : ℕ}

theorem variation_cost (he : 0 < ε) (hu : ε ≤ 1) (hs : ε ≤ δT)
    (hn : 2 ≤ n) (hE : 0 ≤ E) (hm : M ≤ 32 * (|stockBound ε n| * E)) :
    M * ε^(2*n) ≤ E := by
  have h0 := hs.trans (δT_le_θT.trans θT_le_small)
  have hr : 0 ≤ QAGauge.rawFactor CresT := by unfold QAGauge.rawFactor; linarith [CresT_ge_two]
  have h : 32 * QAGauge.rawFactor CresT * ε^n ≤ 1 := calc
    _ ≤ 32 * QAGauge.rawFactor CresT * ε^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.le hu hn) (by positivity)
    _ = 32 * (QAGauge.rawFactor CresT * ε) * ε := by ring
    _ ≤ 32 * 10 * ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (raw_factor_small he hs) (by norm_num)) he.le
    _ ≤ _ := by linarith
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ ε^(2*n))).trans ?_
  unfold stockBound
  rw [one_mul,Real.rpow_neg he.le,Real.rpow_natCast,abs_of_nonneg (by positivity :
    0 ≤ QAGauge.rawFactor CresT * (ε^n)⁻¹),two_mul,pow_add]
  refine le_trans ?_ (mul_le_of_le_one_left hE h)
  apply le_of_eq
  field_simp

theorem mass_cost (h : Tiny ε) (hn : 1 ≤ n) (hj : j ≤ n)
    (hm : M ≤ (5 * (j:ℝ) + 4) * (3025 * n)) :
    M * ε^(2*n) ≤ 1 := by
  have he := h.pos
  have hu : ε ≤ 1/1000000 := by
    have hx : ε ≤ ε ^ κT := by
      simpa only [Real.rpow_one] using h.power (show κT ≤ (1:ℝ) by unfold κT; norm_num)
    exact hx.trans (h.aux.trans (δT_le_θT.trans (θT_le_small.trans (by norm_num))))
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hj' : (j:ℝ) ≤ n := by exact_mod_cast hj
  have h₂ : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h₃ : M ≤ (9 * (2:ℝ)^n) * (3025 * (2:ℝ)^n) :=
    hm.trans (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
  refine (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ ε^(2*n))).trans ?_
  have hh : (2*ε)^n ≤ 2*ε := pow_le_of_le_one (by positivity) (by linarith) (by omega)
  calc
    _ = (9*3025) * ((2*ε)^n)^2 := by rw [mul_pow,two_mul,pow_add]; ring
    _ ≤ (9*3025) * ((2:ℝ)/1000000)^2 := by
      have : (2*ε)^n ≤ 2/1000000 := by linarith
      gcongr
    _ ≤ _ := by norm_num

end QAShell
