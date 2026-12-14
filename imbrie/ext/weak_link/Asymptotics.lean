import imbrie.ext.weak_link.Events

/-!
Elementary real-analysis facts about the scales `cutLevel`, `epsLevel`, `blockLen`,
`gapLevel`, `crossLevel` of the single-scale argument (see `PROOF.md`).

The inequalities between the scales in `eventually_scales` are proved for all
`L ≥ ⌈exp 20000⌉₊`; the threshold is far from optimal and chosen to make the estimates
trivial.
-/

open Real

noncomputable section

namespace WeakLink

private lemma le_exp_self (t : ℝ) : t ≤ exp t := by linarith [add_one_le_exp t]

private lemma pow_le_exp_mul {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : c ^ n ≤ exp (c * n) := by
  rw [mul_comm, exp_nat_mul]
  exact pow_le_pow_left₀ hc (le_exp_self c) n

private lemma natCast_pow_eq_exp {L : ℕ} (hL : 1 ≤ L) (n : ℕ) :
    (L : ℝ) ^ n = exp (n * log L) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [exp_nat_mul, exp_log hL']

private lemma blockLen_pos (L : ℕ) : 0 < blockLen L := Nat.succ_pos _

private lemma blockLen_cast (L : ℕ) :
    (blockLen L : ℝ) = (⌈16 * (log L) ^ (4 / 3 : ℝ)⌉₊ : ℝ) + 1 := by
  simp [blockLen]

private lemma gapBase_one_le (L : ℕ) (hL : 1 ≤ L) :
    1 ≤ (L : ℝ) ^ 5 * 12 * (blockLen L : ℝ) * 2048 ^ blockLen L := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : (1 : ℝ) ≤ (L : ℝ) ^ 5 := one_le_pow₀ hL'
  have h2 : (1 : ℝ) ≤ blockLen L := by exact_mod_cast blockLen_pos L
  have h3 : (1 : ℝ) ≤ 2048 ^ blockLen L := one_le_pow₀ (by norm_num)
  have h4 : (1 : ℝ) ≤ (L : ℝ) ^ 5 * 12 := by nlinarith
  have h5 : (1 : ℝ) ≤ (L : ℝ) ^ 5 * 12 * (blockLen L : ℝ) := by nlinarith
  nlinarith

theorem gapLevel_pos (L : ℕ) (hL : 1 ≤ L) : 0 < gapLevel L := by
  unfold gapLevel
  exact pow_pos (inv_pos.2 (lt_of_lt_of_le one_pos (gapBase_one_le L hL))) _

theorem gapLevel_le_one (L : ℕ) (hL : 1 ≤ L) : gapLevel L ≤ 1 := by
  unfold gapLevel
  have h := gapBase_one_le L hL
  exact pow_le_one₀ (inv_nonneg.2 (le_trans zero_le_one h)) (inv_le_one_of_one_le₀ h)

theorem crossLevel_pos (L : ℕ) (hL : 1 ≤ L) : 0 < crossLevel L := by
  unfold crossLevel
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  exact div_pos (gapLevel_pos L hL)
    (mul_pos (mul_pos (mul_pos (by norm_num) (by positivity)) (by positivity)) (pow_pos hL' 2))

private lemma one_lt_log {L : ℕ} (hL : 3 ≤ L) : 1 < log (L : ℝ) := by
  have h3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have h : exp 1 < (L : ℝ) := lt_of_lt_of_le (by have := exp_one_lt_d9; linarith) h3
  exact (lt_log_iff_exp_lt (by linarith)).2 h

theorem cutLevel_pos (L : ℕ) (hL : 3 ≤ L) : 0 < cutLevel L := by
  unfold cutLevel
  exact inv_pos.mpr (mul_pos (by norm_num) (rpow_pos_of_pos (by linarith [one_lt_log hL]) _))

theorem cutLevel_le_one (L : ℕ) (hL : 3 ≤ L) : cutLevel L ≤ 1 := by
  apply inv_le_one_of_one_le₀
  have h := one_le_rpow (one_lt_log hL).le (by norm_num : (0 : ℝ) ≤ 1 / 3)
  linarith

/-- A cut bond is weaker than `epsLevel L`. -/
theorem coupling_le_epsLevel (L : ℕ) (hL : 3 ≤ L) (l : ℝ) (hl : |l| ≤ cutLevel L) :
    coupling l ≤ epsLevel L := by
  unfold coupling
  by_cases hl0 : l = 0
  · simp only [hl0, ↓reduceIte]
    exact (exp_pos _).le
  · simp only [hl0, ↓reduceIte]
    unfold epsLevel
    have hx0 : 0 < log (L : ℝ) := by linarith [one_lt_log hL]
    have habs : 0 < |l| := abs_pos.2 hl0
    have h1 : (l⁻¹) ^ 4 = (|l|⁻¹) ^ 4 := by
      rw [← abs_inv, ← abs_pow]
      exact (abs_of_nonneg (by positivity)).symm
    have h2 : (cutLevel L)⁻¹ ≤ |l|⁻¹ := inv_anti₀ habs hl
    have h3 : ((cutLevel L)⁻¹) ^ 4 ≤ (|l|⁻¹) ^ 4 :=
      pow_le_pow_left₀ (inv_nonneg.2 (cutLevel_pos L hL).le) h2 4
    have hpow : (cutLevel L)⁻¹ ^ 4 = 256 * (log (L : ℝ)) ^ (4 / 3 : ℝ) := by
      rw [cutLevel, inv_inv, mul_pow, ← rpow_mul_natCast hx0.le]
      norm_num
    exact exp_le_exp.2 (neg_le_neg (exp_le_exp.2 (hpow.ge.trans (h3.trans_eq h1.symm))))

theorem cutLevel_mul_blockLen (L : ℕ) (hL : 3 ≤ L) :
    4 * Real.log L ≤ cutLevel L * blockLen L := by
  have hx : 0 < log (L : ℝ) := by linarith [one_lt_log hL]
  have hpow : (log (L : ℝ)) ^ (4 / 3 : ℝ) =
      (log (L : ℝ)) ^ (1 / 3 : ℝ) * log L := by
    rw [← rpow_add_one hx.ne']; norm_num
  have hceil := Nat.le_ceil (16 * (log (L : ℝ)) ^ (4 / 3 : ℝ))
  rw [cutLevel, inv_mul_eq_div, le_div_iff₀ (by positivity), blockLen_cast]
  rw [hpow] at hceil ⊢
  linarith

/-- Uniform maximum block length at the balanced cut scale. -/
theorem blockLen_le_log_rpow (L : ℕ) (hx : 1 ≤ log (L : ℝ)) :
    (blockLen L : ℝ) ≤ 18 * (log (L : ℝ)) ^ (4 / 3 : ℝ) := by
  have hy := one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 4 / 3)
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 16 * (log (L : ℝ)) ^ (4 / 3 : ℝ))
  rw [blockLen_cast]
  linarith

/-- The unchanged window tests in the bulk theorem also detect cuts at the balanced scale. -/
theorem eventually_bulk_cutLevel : ∀ᶠ L : ℕ in Filter.atTop,
    (log (L : ℝ)) ^ (-(3 / 4 : ℝ)) ≤ cutLevel L := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 12)).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_ge_atTop 4, Filter.eventually_ge_atTop 3] with L h hL
  have hx : 0 < log (L : ℝ) := by linarith [one_lt_log hL]
  rw [rpow_neg hx.le, cutLevel]
  apply inv_anti₀ (by positivity)
  change 4 ≤ (log (L : ℝ)) ^ (5 / 12 : ℝ) at h
  calc
    4 * (log (L : ℝ)) ^ (1 / 3 : ℝ) ≤ _ := mul_le_mul_of_nonneg_right h (rpow_nonneg hx.le _)
    _ = _ := by rw [← rpow_add hx]; norm_num

/-- Up to the logarithmic window the exponential weight costs at most a linear prefactor. -/
theorem exp_half_le_two_mul_length {L r : ℕ} (hL : L ≠ 0) (hr : r ≤ Nat.log 2 L + 1) :
    exp ((r : ℝ) / 2) ≤ 2 * L := by
  let k := Nat.log 2 L + 1
  have hk : 2 ^ k ≤ 2 * L := by
    dsimp [k]
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hL)
  have hrk : (r : ℝ) ≤ k := by exact_mod_cast hr
  calc
    _ ≤ (2 : ℝ) ^ k := by
      rw [← exp_log (by positivity : (0 : ℝ) < 2 ^ k), log_pow]
      exact exp_le_exp.mpr (by nlinarith [log_two_gt_d9, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    _ ≤ _ := by exact_mod_cast hk

/-- Write `x = log L` and `y = x^(4/3)`. The polynomial factor multiplying
`4^ℓ` costs at most `exp(16 + y)`, leaving room beneath `exp(256 y)`. -/
private lemma key_numeric {x y ℓ N : ℝ} (hy : 1 ≤ y) (hxy : x ≤ y)
    (hℓ : ℓ ≤ 18 * y) (hℓ1 : 1 ≤ ℓ) (hx : 1 ≤ x) (hN : N ≤ exp (4 * ℓ)) :
    (192 + x + 2 * exp x + exp x + (4 + 64 * ℓ + 8 * exp x + 2 * x))
      + N * (5 * x + 12 + ℓ + 2048 * ℓ) ≤ exp (256 * y) := by
  have hc : (65536 : ℝ) ≤ exp 16 := by
    have h2 : (2 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 16
    norm_num at hp
    convert hp using 1
  have hlin : 65536 * y ≤ exp (16 + y) := by
    rw [exp_add]
    exact mul_le_mul hc (le_exp_self _) (by linarith) (exp_pos _).le
  have hb : 0 ≤ 5 * x + 12 + ℓ + 2048 * ℓ := by linarith
  have hprod : N * (5 * x + 12 + ℓ + 2048 * ℓ) ≤ exp (16 + 73 * y) := by
    calc
      _ ≤ exp (4 * ℓ) * exp (16 + y) := mul_le_mul hN (by linarith) hb (exp_pos _).le
      _ = exp (4 * ℓ + (16 + y)) := (exp_add ..).symm
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have hrest : 196 + 3 * x + 64 * ℓ ≤ exp (16 + 73 * y) :=
    (show 196 + 3 * x + 64 * ℓ ≤ exp (16 + y) by linarith).trans
      (exp_le_exp.mpr (by linarith))
  have hL : exp x ≤ exp (16 + 73 * y) := exp_le_exp.mpr (by linarith)
  have htot : 13 * exp (16 + 73 * y) ≤ exp (256 * y) := by
    calc
      _ ≤ exp 13 * exp (16 + 73 * y) :=
        mul_le_mul_of_nonneg_right (le_exp_self _) (exp_pos _).le
      _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  linarith

private lemma final_aux {A D P E : ℝ} (hD : 0 < D) (hP : 0 < P) (hE : 0 < E)
    (h : A * D * P ≤ E) : A * E⁻¹ ≤ P⁻¹ / D := by
  rw [le_div_iff₀ hD, ← one_div P, le_div_iff₀ hP]
  have h' : A * E⁻¹ * D * P = A * D * P / E := by
    rw [div_eq_mul_inv]
    ring
  rw [h', div_le_one hE]
  exact h

/-- Lower bound for the single-scale proof with the present gap certificate.
Covering windows requires `4 log L ≤ c ℓ`. If the cut strength already lies
below `base^(-4^ℓ)` with `base ≥ e`, then `ℓ ≥ (4 log L)^(4/3)`. -/
theorem block_length_needed_for_gap_bound {L ℓ : ℕ} {c base : ℝ}
    (hL : 1 ≤ L) (hc : 0 < c) (hb : exp 1 ≤ base)
    (hcover : 4 * log (L : ℝ) ≤ c * ℓ)
    (hgap : exp (-exp (c⁻¹ ^ 4)) ≤ base⁻¹ ^ (4 ^ ℓ : ℕ)) :
    (4 * log (L : ℝ)) ^ (4 / 3 : ℝ) ≤ ℓ := by
  have hbase : 0 < base := (exp_pos _).trans_le hb
  have hε := hgap.trans (pow_le_pow_left₀ (inv_nonneg.mpr hbase.le)
    (inv_anti₀ (exp_pos _) hb) (4 ^ ℓ))
  rw [← exp_neg, ← exp_nat_mul, exp_le_exp] at hε
  push_cast at hε
  have hell : (ℓ : ℝ) ≤ c⁻¹ ^ 4 := by
    apply exp_le_exp.mp
    calc
      exp (ℓ : ℝ) = (exp 1) ^ ℓ := by rw [← exp_nat_mul, mul_one]
      _ ≤ (4 : ℝ) ^ ℓ := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
      _ ≤ _ := by linarith
  rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos hc 4)] at hell
  have hlog : 0 ≤ log (L : ℝ) := log_nonneg (by exact_mod_cast hL)
  have hp := pow_le_pow_left₀ (by linarith : 0 ≤ 4 * log (L : ℝ)) hcover 4
  have hcube : (4 * log (L : ℝ)) ^ 4 ≤ (ℓ : ℝ) ^ 3 := by
    rw [mul_pow] at hp
    have hmul := mul_le_mul_of_nonneg_right hell (pow_nonneg (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ) 3)
    linarith only [hp, show c ^ 4 * (ℓ : ℝ) ^ 4 ≤ (ℓ : ℝ) ^ 3 by linear_combination hmul]
  have h := rpow_le_rpow (pow_nonneg (by linarith : 0 ≤ 4 * log (L : ℝ)) 4) hcube
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← rpow_natCast (4 * log (L : ℝ)) 4, ← rpow_mul (by positivity : 0 ≤ 4 * log (L : ℝ)),
    ← rpow_natCast (ℓ : ℝ) 3, ← rpow_mul (Nat.cast_nonneg ℓ)] at h
  norm_num at h ⊢
  exact h

/-- The inequalities between the scales that hold for all large `L`. -/
theorem eventually_scales : ∀ᶠ L : ℕ in Filter.atTop,
    blockLen L ≤ L ∧
    Real.exp (Real.sqrt (blockLen L)) ≤ (L : ℝ) ^ 3 ∧
    192 * (L : ℝ) * 2 ^ L * Real.exp L * epsLevel L ≤ crossLevel L := by
  rw [Filter.eventually_atTop]
  refine ⟨⌈exp 20000⌉₊, fun L hL => ?_⟩
  have hLe : exp 20000 ≤ (L : ℝ) := Nat.ceil_le.1 hL
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (exp_pos _) hLe
  have hL1 : 1 ≤ L := Nat.cast_pos.1 hL0
  have hx : 20000 ≤ log (L : ℝ) := (le_log_iff_exp_le hL0).2 hLe
  have hLx : (L : ℝ) = exp (log (L : ℝ)) := (exp_log hL0).symm
  have hℓ := blockLen_le_log_rpow L (by linarith)
  have hxy : log (L : ℝ) ≤ (log (L : ℝ)) ^ (4 / 3 : ℝ) := by
    simpa using rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ log (L : ℝ))
      (by norm_num : (1 : ℝ) ≤ 4 / 3)
  have hℓ6 : (blockLen L : ℝ) ≤ 6 * (log (L : ℝ)) ^ 2 := by
    have hroot : 3 ≤ (log (L : ℝ)) ^ (2 / 3 : ℝ) := by
      have h := rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 27)
        (by linarith : 27 ≤ log (L : ℝ)) (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have h27 : (27 : ℝ) ^ (2 / 3 : ℝ) = 9 := by
        rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) by norm_num, ← rpow_mul (by norm_num)]
        norm_num
      linarith
    have h := mul_le_mul_of_nonneg_right hroot
      (rpow_nonneg (by linarith : 0 ≤ log (L : ℝ)) (4 / 3 : ℝ))
    rw [← rpow_add (by linarith : 0 < log (L : ℝ)), show (2/3 : ℝ) + 4/3 = 2 by norm_num,
      rpow_two] at h
    linarith
  have hℓ1 : (1 : ℝ) ≤ blockLen L := by exact_mod_cast blockLen_pos L
  -- (a)
  have hx2 : 6 * (log (L : ℝ)) ^ 2 ≤ exp (log (L : ℝ)) := by
    have h3 : exp (log (L : ℝ)) = exp (log (L : ℝ) / 3) ^ 3 := by
      rw [← exp_nat_mul]
      congr 1
      push_cast
      ring
    have h4 : (log (L : ℝ) / 3) ^ 3 ≤ exp (log (L : ℝ) / 3) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (le_exp_self _) 3
    have h5 : 6 * (log (L : ℝ)) ^ 2 ≤ (log (L : ℝ) / 3) ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (log (L : ℝ)))
        (show (0 : ℝ) ≤ log (L : ℝ) - 162 by linarith)]
    linarith
  have ha : blockLen L ≤ L := by
    exact_mod_cast hℓ6.trans (hx2.trans hLx.ge)
  -- (b)
  have hb : exp (sqrt (blockLen L)) ≤ (L : ℝ) ^ 3 := by
    have h1 : sqrt (blockLen L) ≤ 3 * log (L : ℝ) := by
      rw [sqrt_le_iff]
      constructor
      · linarith
      · nlinarith [sq_nonneg (log (L : ℝ))]
    have h2 := natCast_pow_eq_exp hL1 3
    push_cast at h2
    rw [h2]
    exact exp_le_exp.2 h1
  -- (c)
  have hc : 192 * (L : ℝ) * 2 ^ L * exp L * epsLevel L ≤ crossLevel L := by
    have hD : (0 : ℝ) < 4 * 64 ^ blockLen L * 8 ^ L * (L : ℝ) ^ 2 :=
      mul_pos (mul_pos (mul_pos (by norm_num) (by positivity)) (by positivity)) (pow_pos hL0 2)
    have hB1 := gapBase_one_le L hL1
    have hB0 : 0 < (L : ℝ) ^ 5 * 12 * (blockLen L : ℝ) * 2048 ^ blockLen L :=
      lt_of_lt_of_le one_pos hB1
    have hE : 0 < exp (exp (256 * (log (L : ℝ)) ^ (4 / 3 : ℝ))) := exp_pos _
    have heps : epsLevel L = (exp (exp (256 * (log (L : ℝ)) ^ (4 / 3 : ℝ))))⁻¹ := by
      unfold epsLevel
      rw [exp_neg]
    have hcross : crossLevel L =
        (((L : ℝ) ^ 5 * 12 * (blockLen L : ℝ) * 2048 ^ blockLen L) ^ (4 ^ blockLen L))⁻¹
          / (4 * 64 ^ blockLen L * 8 ^ L * (L : ℝ) ^ 2) := by
      unfold crossLevel gapLevel
      rw [inv_pow]
    -- factor bounds
    have h192 : (192 : ℝ) ≤ exp 192 := le_exp_self _
    have h4 : (4 : ℝ) ≤ exp 4 := le_exp_self _
    have h12 : (12 : ℝ) ≤ exp 12 := le_exp_self _
    have hLL : (L : ℝ) ≤ exp (log (L : ℝ)) := hLx.le
    have h2L : (2 : ℝ) ^ L ≤ exp (2 * L) := pow_le_exp_mul (by norm_num) L
    have h8L : (8 : ℝ) ^ L ≤ exp (8 * L) := pow_le_exp_mul (by norm_num) L
    have h64 : (64 : ℝ) ^ blockLen L ≤ exp (64 * blockLen L) :=
      pow_le_exp_mul (by norm_num) _
    have h2048 : (2048 : ℝ) ^ blockLen L ≤ exp (2048 * blockLen L) :=
      pow_le_exp_mul (by norm_num) _
    have hL2 : (L : ℝ) ^ 2 ≤ exp (2 * log (L : ℝ)) := by
      have h := natCast_pow_eq_exp hL1 2
      push_cast at h
      exact h.le
    have hL5 : (L : ℝ) ^ 5 ≤ exp (5 * log (L : ℝ)) := by
      have h := natCast_pow_eq_exp hL1 5
      push_cast at h
      exact h.le
    have hℓe : (blockLen L : ℝ) ≤ exp (blockLen L) := le_exp_self _
    have hA : 192 * (L : ℝ) * 2 ^ L * exp L * (4 * 64 ^ blockLen L * 8 ^ L * (L : ℝ) ^ 2)
        ≤ exp (192 + log (L : ℝ) + 2 * L + L
            + (4 + 64 * blockLen L + 8 * L + 2 * log (L : ℝ))) := by
      simp only [exp_add]
      gcongr
    have hB : (L : ℝ) ^ 5 * 12 * (blockLen L : ℝ) * 2048 ^ blockLen L
        ≤ exp (5 * log (L : ℝ) + 12 + blockLen L + 2048 * blockLen L) := by
      simp only [exp_add]
      gcongr
    have hBN : ((L : ℝ) ^ 5 * 12 * (blockLen L : ℝ) * 2048 ^ blockLen L) ^ (4 ^ blockLen L)
        ≤ exp (((4 ^ blockLen L : ℕ) : ℝ)
            * (5 * log (L : ℝ) + 12 + blockLen L + 2048 * blockLen L)) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ hB0.le hB _
    have hN : ((4 ^ blockLen L : ℕ) : ℝ) ≤ exp (4 * blockLen L) := by
      push_cast
      exact pow_le_exp_mul (by norm_num) _
    have key : 192 * (L : ℝ) * 2 ^ L * exp L * (4 * 64 ^ blockLen L * 8 ^ L * (L : ℝ) ^ 2)
        * ((L : ℝ) ^ 5 * 12 * (blockLen L : ℝ) * 2048 ^ blockLen L) ^ (4 ^ blockLen L)
        ≤ exp (exp (256 * (log (L : ℝ)) ^ (4 / 3 : ℝ))) := by
      refine (mul_le_mul hA hBN (pow_pos hB0 _).le (exp_pos _).le).trans ?_
      rw [← exp_add]
      have h := key_numeric (by linarith : 1 ≤ (log (L : ℝ)) ^ (4 / 3 : ℝ))
        hxy hℓ hℓ1 (by linarith) hN
      rw [exp_log hL0] at h
      exact exp_le_exp.2 h
    rw [heps, hcross]
    exact final_aux hD (pow_pos hB0 _) hE key
  exact ⟨ha, hb, hc⟩

end WeakLink