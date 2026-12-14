import imbrie.ext.heavy_tail.Main

/-!
# A bounded site law with smooth site functions

No heavy part, and the tilt

  `tilt l = exp (-exp (l⁻⁸)) / 2`   (and `0` at `l = 0`),

a smooth function of `l`, flat at `0`. The Hamiltonian is

  `H_L = ∑_i u_i (a (l_i) σ^z_i + b (l_i) σ^x_i) + ∑_i σ^z_i σ^z_{i+1}`,

with `u_i`, `l_i` independent and uniform on `[-1, 1]` and
`(a, b) = ((1 - t²), 2t) / (1 + t²)`, `t = tilt l`. Every coefficient is bounded, and the
site term is a smooth function of `(u_i, l_i)`. A site whose field is almost parallel to the
coupling axis is almost classical: it plays the role of a weak link.
-/

open MBL MeasureTheory

noncomputable section

namespace HeavyTail

/-- Tangent of half the angle between the field axis and the `z` axis. -/
def smoothTilt (l : ℝ) : ℝ := if l = 0 then 0 else Real.exp (-Real.exp ((l⁻¹) ^ 8)) / 2

/-- The scales are at most doubly exponential in `n²`. -/
theorem Q_le (n : ℕ) : Q n ≤ 2 ^ 2 ^ (n ^ 2 + 3 * n + 5) := le_rfl

theorem two_pow_le_exp (m : ℕ) : (2 : ℝ) ^ m ≤ Real.exp m := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ m ≤ Real.exp 1 ^ m := pow_le_pow_left₀ (by norm_num) h m
    _ = Real.exp m := by rw [← Real.exp_nat_mul, mul_one]

/-- The bounded site law with a smooth tilt. -/
@[instance_reducible]
def smooth : Site where
  pin := fun _ _ => 0
  tilt := smoothTilt
  pin_nonneg' := fun _ _ => le_rfl
  pin_of_frz' := fun _ _ _ _ => ⟨0, by simp⟩
  pin_le' := fun _ _ _ _ _ => Nat.cast_nonneg _
  tilt_nonneg' := by
    intro l
    unfold smoothTilt
    split_ifs
    · exact le_rfl
    · positivity
  measurable_pin' := fun _ => measurable_const
  measurable_tilt' := by
    unfold smoothTilt
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (((measurable_inv.pow_const 8).exp.neg.exp).div_const 2)
  res := fun _ => ∅
  law_res' := by
    intro n o _
    simp

/-- The smooth tilt is below the inverse scale at frozen sites. -/
theorem smooth_aligned : @Aligned smooth := by
    intro n l h
    show 2 * smoothTilt l ≤ _
    have hQ : (0 : ℝ) < Q n := by exact_mod_cast Q_pos n
    by_cases hl : l = 0
    · simp only [smoothTilt, hl, ↓reduceIte, mul_zero]
      positivity
    · have hn := h.1
      have hl0 : 0 < |l| := abs_pos.mpr hl
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      -- `l⁻⁸ ≥ 256 n²`
      have h4 : 16 * (n : ℝ) ≤ |l|⁻¹ ^ 4 := by
        have := pow_le_pow_left₀ (by have := cutLevel_pos hn; positivity) (inv_anti₀ hl0 h.2) 4
        rwa [cutLevel_inv_pow hn] at this
      have h8 : (l⁻¹) ^ 8 = (|l|⁻¹ ^ 4) ^ 2 := by
        rw [← pow_mul, ← abs_inv]
        exact (Even.pow_abs (by decide) _).symm
      have hk : ((n ^ 2 + 3 * n + 5 : ℕ) : ℝ) ≤ (l⁻¹) ^ 8 := by
        rw [h8]
        push_cast
        nlinarith [mul_self_le_mul_self (by positivity) h4]
      -- `Q n ≤ exp (exp (l⁻⁸))`
      have hq : (Q n : ℝ) ≤ Real.exp (Real.exp ((l⁻¹) ^ 8)) := by
        calc (Q n : ℝ) ≤ ((2 ^ 2 ^ (n ^ 2 + 3 * n + 5) : ℕ) : ℝ) := by exact_mod_cast Q_le n
          _ = (2 : ℝ) ^ (2 ^ (n ^ 2 + 3 * n + 5) : ℕ) := by push_cast; rfl
          _ ≤ Real.exp ((2 ^ (n ^ 2 + 3 * n + 5) : ℕ) : ℝ) := two_pow_le_exp _
          _ ≤ Real.exp (Real.exp ((n ^ 2 + 3 * n + 5 : ℕ) : ℝ)) := by
              apply Real.exp_le_exp.mpr
              push_cast
              exact_mod_cast two_pow_le_exp (n ^ 2 + 3 * n + 5)
          _ ≤ _ := Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hk)
      simp only [smoothTilt, hl, ↓reduceIte]
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_neg]
      exact inv_anti₀ hQ hq

/-- **The bounded chain with smooth site functions is ensemble PLIOM localized.** -/
theorem smooth_isPLIOMLocalized :
    MBL.IsPLIOMLocalized WeakLink.law (@hamiltonian smooth) (3/4) :=
  @isPLIOMLocalized smooth (@restorable_of_aligned smooth smooth_aligned rfl)

end HeavyTail
