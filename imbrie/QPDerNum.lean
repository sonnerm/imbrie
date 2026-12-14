import imbrie.PrefixInventoryStep

/-! # QPDerNum · the numeric closure of the derivative clause `der` at the first clock (package DER)

Log: `QP_DER_log.md` §3. The jet (one-derivative) version of the weighted prefix inventory
(`QPDerInvW`, `QPDerFam`, design in the log) bounds the derivative of the prefix part `prefD` of a
first-clock row along a hard pivot line by

  `|∂_u prefD| ≤ (A/τ₀) Σ_{p<P} p B_J^p`,   `B_J = growth(2C₀)^{39} |γ|/ε^{κ_pre}`,

with `A = 2(2C₀ + 3C₁)/C₀` (`C₀ = sup|χ|`, `C₁ = sup|χ'|`; for `Cutoff.witness`, `C₀ = 1`,
`C₁ ≤ 64`, so `A ≤ 388`). This file closes the arithmetic at `F3`: `|γ| = ε^{162}`,
`κ_pre ≤ 1`, `ε ≤ ePre = (τ₀/(8G^{40}))²` with `G = growth 1 = 8e^{12}` (`QPConstEx.ePre`), so
`B_J ≤ τ₀/4096` (`bJ_le`) and the bound is `≤ A/2048 ≤ 2/5` for `A ≤ 800` (`der_closure`).
No hypothesis beyond these inequalities. -/

set_option autoImplicit false

noncomputable section

namespace QPDerNum
open ImbrieModel.Prefix.Inventory

/-- `Σ_{p<P} p x^p ≤ 2x` for `0 ≤ x ≤ 1/4`. -/
theorem sum_mul_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4) (P : ℕ) :
    ∑ p ∈ Finset.range P, (p : ℝ) * x ^ p ≤ 2 * x := by
  rcases P with _ | P
  · rw [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg zero_le_two hx0
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have hterm : ∀ p : ℕ, ((p + 1 : ℕ) : ℝ) * x ^ (p + 1) ≤ x * (2 * x) ^ p := by
    intro p
    have h2 : ((p + 1 : ℕ) : ℝ) ≤ 2 ^ p := by
      exact_mod_cast Nat.lt_two_pow_self
    calc ((p + 1 : ℕ) : ℝ) * x ^ (p + 1) ≤ 2 ^ p * x ^ (p + 1) :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg hx0 _)
      _ = x * (2 * x) ^ p := by rw [mul_pow, pow_succ, ← mul_assoc, mul_comm _ x]
  have h2x_le : 2 * x ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left hx zero_le_two).trans (le_of_eq ?_)
    rw [← mul_div_assoc,
      show (4 : ℝ) = 2 * 2 by exact_mod_cast (by decide : 4 = 2 * 2),
      mul_div_mul_left _ _ two_ne_zero]
  have h12 : (1 : ℝ) / 2 ≤ 1 - 2 * x := by
    have hsub := sub_le_sub_left h2x_le 1
    rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by
      rw [sub_eq_iff_eq_add, add_halves]] at hsub
  have hpos : 0 < 1 - 2 * x := lt_of_lt_of_le (div_pos one_pos two_pos) h12
  have hg : ∑ p ∈ Finset.range P, (2 * x) ^ p ≤ 2 := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := P) (mul_nonneg zero_le_two hx0)
      (sub_pos.mp hpos)
    rw [← Finset.range_eq_Ico, pow_zero] at h
    refine h.trans ?_
    rw [div_le_iff₀ hpos]
    have h1 := mul_le_mul_of_nonneg_left h12 zero_le_two
    rwa [mul_one_div_cancel two_ne_zero] at h1
  calc ∑ p ∈ Finset.range P, ((p + 1 : ℕ) : ℝ) * x ^ (p + 1)
      ≤ ∑ p ∈ Finset.range P, x * (2 * x) ^ p := Finset.sum_le_sum fun p _ => hterm p
    _ = x * ∑ p ∈ Finset.range P, (2 * x) ^ p := by rw [Finset.mul_sum]
    _ ≤ x * 2 := mul_le_mul_of_nonneg_left hg hx0
    _ = 2 * x := mul_comm x 2

/-- `growth 2 ≤ growth 1 ^ 2` (`8e^{24} ≤ 64 e^{24}`). -/
theorem growth_two_le : growth 2 ≤ growth 1 ^ 2 := by
  unfold growth
  rw [mul_pow, ← Real.exp_nat_mul,
    show (2 : ℕ) * (12 * (1 : ℝ)) = 12 * 2 by exact_mod_cast (by decide : 2 * (12 * 1) = 12 * 2)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by decide : 8 ≤ 8 ^ 2)) (Real.exp_nonneg _)

theorem growth_one_ge_eight : 8 ≤ growth 1 := by
  unfold growth
  exact le_mul_of_one_le_right (Nat.cast_nonneg 8)
    (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg 12) zero_le_one))

/-- **The jet base at `F3` is below `τ₀/4096`.** `B_J = growth(2)^{39} |γ|/ε^κ` with `|γ| = ε^{162}`,
`ε ≤ (τ₀/(8G^{40}))²`, `0 < τ₀ ≤ 1`, `κ ≤ 1`. -/
theorem bJ_le {τ ε κ γ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hε0 : 0 < ε)
    (hε : ε ≤ (τ / (8 * growth 1 ^ 40)) ^ 2) (hκ1 : κ ≤ 1)
    (hγ : |γ| = ε ^ (162 : ℝ)) :
    growth 2 ^ 39 * (|γ| / ε ^ κ) ≤ τ / 4096 := by
  have hG8 := growth_one_ge_eight
  have h18 : (1 : ℝ) ≤ 8 := by exact_mod_cast (by decide : 1 ≤ 8)
  have hG1 : 1 ≤ growth 1 := h18.trans hG8
  have hG0 : 0 < growth 1 := lt_of_lt_of_le zero_lt_one hG1
  -- `ε ≤ 1`
  have hpow : 1 ≤ growth 1 ^ 40 := one_le_pow₀ hG1
  have hden : 1 ≤ 8 * growth 1 ^ 40 := one_le_mul_of_one_le_of_one_le h18 hpow
  have hε1 : ε ≤ 1 := by
    refine hε.trans ?_
    rw [div_pow, div_le_one (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hden))]
    exact (pow_le_one₀ hτ0.le hτ1).trans (one_le_pow₀ hden)
  -- `|γ|/ε^κ ≤ ε`
  have hq : |γ| / ε ^ κ ≤ ε := by
    rw [hγ, div_le_iff₀ (Real.rpow_pos_of_pos hε0 _)]
    have h1 : ε ^ (162 : ℝ) = ε ^ ((161 - κ : ℝ) + 1 + κ) := by
      congr 1
      rw [add_right_comm, sub_add_cancel]
      exact_mod_cast (by decide : 162 = 161 + 1)
    rw [h1, Real.rpow_add hε0, Real.rpow_add hε0, Real.rpow_one, mul_assoc]
    have h161 : (0 : ℝ) ≤ 161 - κ :=
      sub_nonneg.mpr (hκ1.trans (by exact_mod_cast (by decide : 1 ≤ 161)))
    exact mul_le_of_le_one_left (mul_nonneg hε0.le (Real.rpow_pos_of_pos hε0 _).le)
      (Real.rpow_le_one hε0.le hε1 h161)
  -- `growth 2^39 ≤ growth 1^78`
  have hG2 : growth 2 ^ 39 ≤ growth 1 ^ 78 := by
    calc growth 2 ^ 39 ≤ (growth 1 ^ 2) ^ 39 :=
          pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg 8) (Real.exp_nonneg _)) growth_two_le 39
      _ = growth 1 ^ 78 := by rw [← pow_mul]
  have hb0 : 0 ≤ |γ| / ε ^ κ := div_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hε0 _).le
  calc growth 2 ^ 39 * (|γ| / ε ^ κ) ≤ growth 1 ^ 78 * ε :=
        mul_le_mul hG2 hq hb0 (pow_nonneg hG0.le _)
    _ ≤ growth 1 ^ 78 * (τ / (8 * growth 1 ^ 40)) ^ 2 :=
        mul_le_mul_of_nonneg_left hε (pow_nonneg hG0.le _)
    _ = τ ^ 2 / (64 * growth 1 ^ 2) := by
        rw [div_pow, mul_pow, ← pow_mul, show (40 * 2 : ℕ) = 78 + 2 from rfl, pow_add,
          show (8 : ℝ) ^ 2 = 64 by exact_mod_cast (by decide : 8 ^ 2 = 64),
          ← mul_div_assoc, mul_left_comm (64 : ℝ),
          mul_div_mul_left _ _ (pow_ne_zero 78 hG0.ne')]
    _ ≤ τ / 4096 := by
        have h64 : (64 : ℝ) ≤ growth 1 ^ 2 := by
          rw [show (64 : ℝ) = 8 ^ 2 by exact_mod_cast (by decide : 64 = 8 ^ 2)]
          exact pow_le_pow_left₀ (Nat.cast_nonneg 8) hG8 2
        have h4096 : (4096 : ℝ) ≤ 64 * growth 1 ^ 2 := by
          rw [show (4096 : ℝ) = 64 * 64 by exact_mod_cast (by decide : 4096 = 64 * 64)]
          exact mul_le_mul_of_nonneg_left h64 (Nat.cast_nonneg 64)
        have hτ2 : τ ^ 2 ≤ τ := by rw [sq]; exact mul_le_of_le_one_right hτ0.le hτ1
        exact div_le_div₀ hτ0.le hτ2 (Nat.cast_pos.mpr (by decide)) h4096

/-- **The numeric closure of `der` at `F3`**: `(A/τ₀) Σ_{p<P} p B_J^p ≤ 2/5` for `0 ≤ A ≤ 800`. -/
theorem der_closure {τ ε κ γ A : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hε0 : 0 < ε)
    (hε : ε ≤ (τ / (8 * growth 1 ^ 40)) ^ 2) (hκ1 : κ ≤ 1)
    (hγ : |γ| = ε ^ (162 : ℝ)) (hA0 : 0 ≤ A) (hA : A ≤ 800) (P : ℕ) :
    A / τ * ∑ p ∈ Finset.range P, (p : ℝ) * (growth 2 ^ 39 * (|γ| / ε ^ κ)) ^ p ≤ 2 / 5 := by
  set x := growth 2 ^ 39 * (|γ| / ε ^ κ)
  have hx := bJ_le hτ0 hτ1 hε0 hε hκ1 hγ
  have hx0 : 0 ≤ x := mul_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg 8) (Real.exp_nonneg _)) _)
    (div_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hε0 _).le)
  have hx4 : x ≤ 1 / 4 := hx.trans (div_le_div₀ zero_le_one hτ1 (Nat.cast_pos.mpr (by decide))
    (by exact_mod_cast (by decide : 4 ≤ 4096)))
  have hs := sum_mul_pow_le hx0 hx4 P
  have hAτ : 0 ≤ A / τ := div_nonneg hA0 hτ0.le
  calc A / τ * ∑ p ∈ Finset.range P, (p : ℝ) * x ^ p ≤ A / τ * (2 * x) :=
        mul_le_mul_of_nonneg_left hs hAτ
    _ ≤ A / τ * (2 * (τ / 4096)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx zero_le_two) hAτ
    _ = A / 2048 := by
        rw [← mul_div_assoc, ← mul_div_mul_comm,
          show A * (2 * τ) = τ * (2 * A) by rw [mul_comm (2 : ℝ) τ, mul_left_comm, mul_comm A 2],
          mul_div_mul_left _ _ hτ0.ne',
          show (4096 : ℝ) = 2 * 2048 by exact_mod_cast (by decide : 4096 = 2 * 2048),
          mul_div_mul_left _ _ two_ne_zero]
    _ ≤ 2 / 5 := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))]
        exact (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg 5)).trans
          (by exact_mod_cast (by decide : 800 * 5 ≤ 2 * 2048))

end QPDerNum
