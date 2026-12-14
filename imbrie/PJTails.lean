import Mathlib.Analysis.PSeries

noncomputable section

namespace ImbrieModel.PJTails

/-- The logarithmic tail `T_c(t) = exp(-c [log(e+t)]^z)` of `fixlimit:tails` (line 580). -/
def T (z c t : ℝ) : ℝ := Real.exp (-c * Real.log (Real.exp 1 + t) ^ z)

theorem T_pos (z c t : ℝ) : 0 < T z c t := Real.exp_pos _

/-- `T_c` is nonincreasing on `[0,∞)`. -/
theorem T_anti {z c s t : ℝ} (hz : 0 < z) (hc : 0 ≤ c) (hs : 0 ≤ s) (hst : s ≤ t) :
    T z c t ≤ T z c s := by
  unfold T
  apply Real.exp_le_exp.mpr
  have he : 0 < Real.exp 1 + s := by positivity
  have h1 : Real.log (Real.exp 1 + s) ≤ Real.log (Real.exp 1 + t) :=
    Real.log_le_log he (by linarith)
  have h0 : 0 ≤ Real.log (Real.exp 1 + s) :=
    Real.log_nonneg (by linarith [Real.add_one_le_exp 1])
  have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 h1 hz.le) hc
  linarith

/-- `log(e+x) ≥ 1` for `x ≥ 0`. -/
private theorem one_le_logE {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.log (Real.exp 1 + x) := by
  have h : Real.log (Real.exp 1) ≤ Real.log (Real.exp 1 + x) :=
    Real.log_le_log (Real.exp_pos 1) (by linarith)
  simpa using h

/-- The scalar fact `α y - β y^z ≤ α R` with `R = max 1 ((α/β)^(1/(z-1)))`. -/
private theorem sub_le_aux {α β z y : ℝ} (hα : 0 < α) (hβ : 0 < β) (hz : 1 < z) (hy : 0 ≤ y) :
    α * y - β * y ^ z ≤ α * max 1 ((α / β) ^ (1 / (z - 1))) := by
  set R := max 1 ((α / β) ^ (1 / (z - 1))) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hz1 : 0 < z - 1 := by linarith
  by_cases hyR : y ≤ R
  · have h1 := mul_le_mul_of_nonneg_left hyR hα.le
    have h2 := mul_nonneg hβ.le (Real.rpow_nonneg hy z)
    linarith
  · rw [not_le] at hyR
    have hypos : 0 < y := by linarith
    have h1 : R ^ (z - 1) ≤ y ^ (z - 1) := Real.rpow_le_rpow (by linarith) hyR.le hz1.le
    have h2 : ((α / β) ^ (1 / (z - 1))) ^ (z - 1) ≤ R ^ (z - 1) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) (le_max_right _ _) hz1.le
    rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hz1.ne', Real.rpow_one] at h2
    have h3 : y ^ z = y * y ^ (z - 1) := by
      conv_lhs => rw [show z = 1 + (z - 1) by ring]
      rw [Real.rpow_add hypos, Real.rpow_one]
    have h4 : α / β ≤ y ^ (z - 1) := h2.trans h1
    have h5 : α ≤ β * y ^ (z - 1) := by
      rw [div_le_iff₀ hβ] at h4; linarith
    have h6 : α * y ≤ β * y ^ z := by
      have := mul_le_mul_of_nonneg_right h5 hypos.le
      rw [h3]; linarith
    have h7 : 0 ≤ α * R := mul_nonneg hα.le (by linarith)
    linarith

/-- Log comparison: `log(e+ax+b) ≥ κ log(e+x)` for all `x ≥ 0`. -/
private theorem log_compare {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x : ℝ, 0 ≤ x →
      κ * Real.log (Real.exp 1 + x) ≤ Real.log (Real.exp 1 + (a * x + b)) := by
  set s := min a 1 with hs
  have hs0 : 0 < s := lt_min ha one_pos
  have hs1 : s ≤ 1 := min_le_right _ _
  have hsa : s ≤ a := min_le_left _ _
  set ℓ := - Real.log s with hℓ
  have hℓ0 : 0 ≤ ℓ := by
    have := Real.log_nonpos hs0.le hs1; rw [hℓ]; linarith
  set L0 := max 1 (2 * ℓ) with hL0
  have hL01 : 1 ≤ L0 := le_max_left _ _
  have hL0pos : 0 < L0 := by linarith
  refine ⟨min (1 / 2) (1 / L0), lt_min (by norm_num) (by positivity), ?_⟩
  intro x hx
  have hL1 := one_le_logE hx
  have hxb : 0 ≤ a * x + b := by positivity
  have hge : s * (Real.exp 1 + x) ≤ Real.exp 1 + (a * x + b) := by
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    have h1 := mul_le_mul_of_nonneg_right hs1 he.le
    have h2 := mul_le_mul_of_nonneg_right hsa hx
    linarith
  have hlog1 : Real.log (s * (Real.exp 1 + x)) ≤ Real.log (Real.exp 1 + (a * x + b)) :=
    Real.log_le_log (by positivity) hge
  rw [Real.log_mul hs0.ne' (by positivity)] at hlog1
  have hlog2 : 1 ≤ Real.log (Real.exp 1 + (a * x + b)) := one_le_logE hxb
  set L := Real.log (Real.exp 1 + x) with hL
  have hκ1 : min (1 / 2) (1 / L0) ≤ 1 / 2 := min_le_left _ _
  have hκ2 : min (1 / 2) (1 / L0) ≤ 1 / L0 := min_le_right _ _
  have hκ0 : 0 < min (1 / 2) (1 / L0) := lt_min (by norm_num) (by positivity)
  by_cases hLL : L0 ≤ L
  · have : 2 * ℓ ≤ L := (le_max_right _ _).trans hLL
    have hmul := mul_le_mul_of_nonneg_right hκ1 (by linarith : 0 ≤ L)
    linarith
  · rw [not_le] at hLL
    have : min (1 / 2) (1 / L0) * L ≤ 1 / L0 * L0 :=
      mul_le_mul hκ2 hLL.le (by linarith) (by positivity)
    rw [one_div_mul_cancel hL0pos.ne'] at this
    linarith

/-- `T_c(ax+b) ≤ T_{cκ^z}(x)`. -/
private theorem T_compare {z c a b : ℝ} (hz : 1 < z) (hc : 0 < c) (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x : ℝ, 0 ≤ x → T z c (a * x + b) ≤ T z (c * κ ^ z) x := by
  obtain ⟨κ, hκ, h⟩ := log_compare ha hb
  refine ⟨κ, hκ, fun x hx => ?_⟩
  unfold T
  apply Real.exp_le_exp.mpr
  have h1 := Real.rpow_le_rpow (by have := one_le_logE hx; positivity) (h x hx) (by linarith : 0 ≤ z)
  rw [Real.mul_rpow hκ.le (by linarith [one_le_logE hx])] at h1
  have := mul_le_mul_of_nonneg_left h1 hc.le
  linarith

/-- Pointwise core (proof of `fixlimit:tails`, display at line 595):
`(1+x)^k T_c(ax+b) ≤ C (1+x)^{-2} T_{c'}(x)` for `x ≥ 0`. -/
theorem poly_rescale_pointwise {z c a b k : ℝ} (hz : 1 < z) (hc : 0 < c) (ha : 0 < a)
    (hb : 0 ≤ b) (hk : 0 ≤ k) :
    ∃ c' C : ℝ, 0 < c' ∧ 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      (1 + x) ^ k * T z c (a * x + b) ≤ C * ((1 + x) ^ 2)⁻¹ * T z c' x := by
  obtain ⟨κ, hκ, hTc⟩ := T_compare hz hc ha hb
  set d := c * κ ^ z with hd
  have hd0 : 0 < d := mul_pos hc (Real.rpow_pos_of_pos hκ _)
  set M := (k + 2) * max 1 (((k + 2) / (d / 2)) ^ (1 / (z - 1))) with hM
  refine ⟨d / 2, Real.exp M, by positivity, Real.exp_pos _, ?_⟩
  intro x hx
  set L := Real.log (Real.exp 1 + x) with hL
  have hL1 : 1 ≤ L := one_le_logE hx
  have hepos : 0 < Real.exp 1 + x := by positivity
  have h1x : 0 < 1 + x := by linarith
  have hpoly : (1 + x) ^ k * (1 + x) ^ 2 ≤ Real.exp ((k + 2) * L) := by
    have h2 : (1 + x) ^ k * (1 + x) ^ 2 = (1 + x) ^ (k + 2) := by
      rw [Real.rpow_add h1x]; norm_cast
    have h3 : (1 + x) ^ (k + 2) ≤ (Real.exp 1 + x) ^ (k + 2) :=
      Real.rpow_le_rpow h1x.le (by linarith [Real.add_one_le_exp 1]) (by linarith)
    rw [Real.rpow_def_of_pos hepos] at h3
    rw [h2]
    calc _ ≤ _ := h3
      _ = _ := by rw [hL]; ring_nf
  have hsc := sub_le_aux (α := k + 2) (β := d / 2) (z := z) (y := L) (by linarith) (by positivity)
    hz (by linarith)
  have key : (1 + x) ^ k * (1 + x) ^ 2 * T z d x ≤ Real.exp M * T z (d / 2) x := by
    have hTd : T z d x = Real.exp (-d * L ^ z) := rfl
    have hTd2 : T z (d / 2) x = Real.exp (-(d / 2) * L ^ z) := rfl
    rw [hTd, hTd2]
    calc (1 + x) ^ k * (1 + x) ^ 2 * Real.exp (-d * L ^ z)
        ≤ Real.exp ((k + 2) * L) * Real.exp (-d * L ^ z) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = Real.exp (M + ((k + 2) * L - d / 2 * L ^ z - M)) * Real.exp (-(d / 2) * L ^ z) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp M * Real.exp (-(d / 2) * L ^ z) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply Real.exp_le_exp.mpr
          linarith
  have hsq : 0 < (1 + x) ^ 2 := by positivity
  calc (1 + x) ^ k * T z c (a * x + b) ≤ (1 + x) ^ k * T z d x :=
        mul_le_mul_of_nonneg_left (hTc x hx) (Real.rpow_nonneg h1x.le _)
    _ = ((1 + x) ^ 2)⁻¹ * ((1 + x) ^ k * (1 + x) ^ 2 * T z d x) := by field_simp
    _ ≤ ((1 + x) ^ 2)⁻¹ * (Real.exp M * T z (d / 2) x) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- `fixlimit:tails`, the displayed estimate (lines 579–587). -/
theorem tails_sum {z c a b k : ℝ} (hz : 1 < z) (hc : 0 < c) (ha : 0 < a) (hb : 0 ≤ b)
    (hk : 0 ≤ k) :
    ∃ c' C : ℝ, 0 < c' ∧ 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      Summable (fun m : ℕ => (1 + t + m) ^ k * T z c (a * (t + m) + b)) ∧
      ∑' m : ℕ, (1 + t + m) ^ k * T z c (a * (t + m) + b) ≤ C * T z c' t := by
  obtain ⟨c', C, hc', hC, h⟩ := poly_rescale_pointwise hz hc ha hb hk
  have hsum : Summable (fun m : ℕ => (((m : ℝ) + 1) ^ 2)⁻¹) := by
    have := (Real.summable_nat_pow_inv (p := 2)).2 (by norm_num)
    have h2 := (summable_nat_add_iff 1).2 this
    simpa using h2
  set S := ∑' m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹ with hS
  have hS0 : 0 ≤ S := tsum_nonneg (fun m => by positivity)
  refine ⟨c', C * (S + 1), hc', by positivity, fun t ht => ?_⟩
  have hbound : ∀ m : ℕ, (1 + t + m) ^ k * T z c (a * (t + m) + b)
      ≤ (C * T z c' t) * (((m : ℝ) + 1) ^ 2)⁻¹ := by
    intro m
    have hx : 0 ≤ t + m := by positivity
    have := h (t + m) hx
    have e : 1 + t + (m : ℝ) = 1 + (t + m) := by ring
    rw [e]
    refine this.trans ?_
    have hT : T z c' (t + m) ≤ T z c' t := T_anti (by linarith) hc'.le ht (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
    have hinv : ((1 + (t + m)) ^ 2)⁻¹ ≤ (((m : ℝ) + 1) ^ 2)⁻¹ := by
      apply inv_anti₀ (by positivity)
      have : (m : ℝ) + 1 ≤ 1 + (t + m) := by linarith
      exact pow_le_pow_left₀ (by positivity) this 2
    have hTp := T_pos z c' (t + m)
    calc C * ((1 + (t + m)) ^ 2)⁻¹ * T z c' (t + m)
        ≤ C * (((m : ℝ) + 1) ^ 2)⁻¹ * T z c' t := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hinv hC.le) hT hTp.le (by positivity)
      _ = _ := by ring
  have hnn : ∀ m : ℕ, 0 ≤ (1 + t + m) ^ k * T z c (a * (t + m) + b) := fun m =>
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (T_pos _ _ _).le
  have hsum2 : Summable (fun m : ℕ => (C * T z c' t) * (((m : ℝ) + 1) ^ 2)⁻¹) := hsum.mul_left _
  have hs := Summable.of_nonneg_of_le hnn hbound hsum2
  refine ⟨hs, ?_⟩
  calc ∑' m : ℕ, (1 + t + m) ^ k * T z c (a * (t + m) + b)
      ≤ ∑' m : ℕ, (C * T z c' t) * (((m : ℝ) + 1) ^ 2)⁻¹ := hs.tsum_le_tsum hbound hsum2
    _ = (C * T z c' t) * S := tsum_mul_left
    _ ≤ C * (S + 1) * T z c' t := by
        have hpos := mul_pos hC (T_pos z c' t)
        have : (C * T z c' t) * S ≤ (C * T z c' t) * (S + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hpos.le
        linarith

/-- `fixlimit:tails`, the clauses "multiplication by a fixed polynomial, changing the argument by a
positive affine rescaling" (lines 588–590). -/
theorem tails_single {z c a b k : ℝ} (hz : 1 < z) (hc : 0 < c) (ha : 0 < a) (hb : 0 ≤ b)
    (hk : 0 ≤ k) :
    ∃ c' C : ℝ, 0 < c' ∧ 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      (1 + t) ^ k * T z c (a * t + b) ≤ C * T z c' t := by
  obtain ⟨c', C, hc', hC, h⟩ := poly_rescale_pointwise hz hc ha hb hk
  refine ⟨c', C, hc', hC, fun t ht => ?_⟩
  refine (h t ht).trans ?_
  have hinv : ((1 + t) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hpos := mul_pos hC (T_pos z c' t)
  have := mul_le_mul_of_nonneg_left hinv hpos.le
  linarith

end ImbrieModel.PJTails
