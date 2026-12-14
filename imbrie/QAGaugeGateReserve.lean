import imbrie.QPConstExLegal

/-! # The local spectral dimension fits in one power of disorder per grade

The prefix threshold already gives `ε ≤ (τ/(8 G^40))²`, where
`G = 8 exp 12`. A guard of a current core has at most `216 n + 1`
spins for a seed of grade `n`. Thus all three powers of the guard
dimension, even with the inverse birth gap scale, are affordable.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical NNReal
open QPConstEx
open ImbrieModel.Prefix.Inventory (growth)

namespace QAGauge.Triangle

variable {ε : ℝ} {ρ0 : ℝ≥0} {n s a : ℕ} {L : ℕ}

theorem guard_card {U : Finset (Fin L)} (h : ∀ x ∈ U, ∀ y ∈ U, y.val ≤ x.val + 216 * n) :
    U.card ≤ 216 * n + 1 := by
  by_cases he : U.Nonempty
  · let x := U.min' he
    have h1 (z : Fin L) (hz : z ∈ U) : x.val ≤ z.val := Fin.le_def.1 (Finset.min'_le _ _ hz)
    calc
      U.card ≤ (Finset.range (216*n+1)).card := by
        refine Finset.card_le_card_of_injOn (fun z => z.val - x.val) ?_ ?_
        · intro z hz
          apply Finset.mem_range.2
          change z.val - x.val < 216*n+1
          have h2 : z.val ≤ x.val + 216*n := h x (Finset.min'_mem _ _) z hz
          omega
        · intro z hz z' hz' heq
          change z.val - x.val = z'.val - x.val at heq
          exact Fin.ext (by have hz1 := h1 z hz; have hz2 := h1 z' hz'; omega)
      _ = _ := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty.1 he,Finset.card_empty]
    exact Nat.zero_le _

theorem guard_growth : (2:ℝ)^18 ≤ growth 1 := by
  have h : (8:ℝ)/3 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  unfold growth
  rw [show (12:ℝ)*1 = (12:ℕ)* (1:ℝ) by norm_num,Real.exp_nat_mul]
  exact le_trans (by norm_num : (2:ℝ)^18 ≤ 8 * (8 / 3 : ℝ)^12)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h _) (by norm_num))

theorem small_charge (hε : 0 < ε) (hp : ε ≤ ePre ρ0) :
    8 * ((2:ℝ)^651) * ε ^ (1/2:ℝ) ≤ τT ρ0 := by
  have hG : 0 < growth 1 := growth_one_pos
  have hτ := τT_pos ρ0
  have h := Real.sqrt_le_sqrt hp
  rw [ePre,Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow] at h
  have hG' : (2:ℝ)^651 ≤ growth 1 ^ 40 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 651 ≤ 18*40)).trans
      (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) guard_growth _)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG' (by norm_num))
    (Real.rpow_nonneg hε.le _)).trans ?_
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp h

theorem reserve (hε : 0 < ε) (hu : ε ≤ 1) (hp : ε ≤ ePre ρ0)
    (hn : 1 ≤ n) (hs : s ≤ 216*n+1) (ha : a ≤ n) :
    4 * ((2:ℝ)^s)^3 * ε^n ≤ τT ρ0 * ε^(κBT * (a:ℝ)) / 2 := by
  have hg := small_charge hε hp
  have hτ := τT_le_one ρ0
  have h11 := pow_le_of_le_one (by positivity) (hg.trans hτ) (Nat.ne_of_gt hn)
  have h1 := h11.trans hg
  rw [mul_pow,mul_pow,← pow_mul] at h1
  have h2 : 8 * ((2:ℝ)^s)^3 ≤ 8^n * 2^(651*n) := by
    rw [← pow_mul]
    exact mul_le_mul (le_self_pow₀ (by norm_num) (Nat.ne_of_gt hn))
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
  have h3 := (mul_le_mul_of_nonneg_right h2
    (pow_nonneg (Real.rpow_nonneg hε.le (1/2:ℝ)) n)).trans h1
  have ha' : κBT * (a:ℝ) ≤ (1/2:ℝ) * n :=
    mul_le_mul (by norm_num [κBT,κT]) (by exact_mod_cast ha) (Nat.cast_nonneg _) (by norm_num)
  have h4 : (ε ^ (1/2:ℝ)) ^ n ≤ ε ^ (κBT * (a:ℝ)) := by
    rw [← Real.rpow_mul_natCast hε.le]
    exact Real.rpow_le_rpow_of_exponent_ge hε hu ha'
  have h5 : (ε ^ (1/2:ℝ)) ^ n * (ε ^ (1/2:ℝ)) ^ n = ε^n := by
    rw [← mul_pow,← Real.rpow_add hε,show (1/2:ℝ)+1/2 = 1 by norm_num,Real.rpow_one]
  have h6 := mul_le_mul h3 h4 (by positivity) (τT_pos ρ0).le
  rw [mul_assoc (8 * ((2:ℝ)^s)^3),h5] at h6
  linarith

end QAGauge.Triangle
