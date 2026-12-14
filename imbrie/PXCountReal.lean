import imbrie.PXCountDefs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # PXCount · the real inequalities of 6.24 and 6.26 -/

open Real

noncomputable section
namespace PX.Count

lemma Kcnt_ge_one (K : Consts) (hK : K.Ok) : 1 ≤ Kcnt K := by
  have h1 : (1:ℝ) ≤ exp 1 ^ 2 := one_le_pow₀ (one_le_exp (by norm_num))
  have h2 : (1:ℝ) ≤ K.s := by exact_mod_cast hK.s_pos
  have h3 : (1:ℝ) ≤ K.Ke := by exact_mod_cast hK.Ke_pos
  have h4 : (1:ℝ) ≤ (K.Cph : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hK.Cph_pos)
  have h5 := hK.Ksh_ge
  unfold Kcnt
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) h1) h2) h5) h3) h4

lemma Ebase_ge_one (K : Consts) (hK : K.Ok) {a : ℕ} (ha : 1 ≤ a) : 1 ≤ Ebase K a := by
  have h1 := Kcnt_ge_one K hK
  have h2 : (1:ℝ) ≤ exp (9 / exp 1) := one_le_exp (by positivity)
  have h3 : (1:ℝ) ≤ (a:ℝ) ^ 9 := one_le_pow₀ (by exact_mod_cast ha)
  unfold Ebase
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3

lemma log_Ebase (K : Consts) (hK : K.Ok) {a : ℕ} (ha : 1 ≤ a) :
    log (Ebase K a) = log (Kcnt K) + 9 / exp 1 + 9 * log a := by
  have h1 := Kcnt_ge_one K hK
  have hA : (0:ℝ) < a := by exact_mod_cast ha
  unfold Ebase
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp, log_pow]
  push_cast; ring

lemma log_le_div_e {y : ℝ} (hy : 0 < y) : log y ≤ y / exp 1 := by
  have := Real.log_le_sub_one_of_pos (show 0 < y / exp 1 by positivity)
  rw [log_div hy.ne' (exp_pos 1).ne', log_exp] at this
  linarith

/-- **6.24, one term**: for `1 ≤ m`, `m a ≤ p`: `(K_cnt (p/m)^9)^m ≤ E^{p/a}`,
`E = K_cnt e^{9/e} a^9`. -/
theorem term_le_E (K : Consts) (hK : K.Ok) {a p m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m)
    (hma : m * a ≤ p) :
    (Kcnt K * ((p : ℝ) / m) ^ 9) ^ m ≤ Ebase K a ^ ((p : ℝ) / a) := by
  have hK1 := Kcnt_ge_one K hK
  have hE1 := Ebase_ge_one K hK ha
  have hA : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hM : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hP : (m:ℝ) * a ≤ p := by exact_mod_cast hma
  have hApos : (0:ℝ) < a := by linarith
  have hMpos : (0:ℝ) < m := by linarith
  set r : ℝ := (p:ℝ) / m with hr
  have hra : (a:ℝ) ≤ r := by rw [hr, le_div_iff₀ hMpos]; linarith
  have hrpos : 0 < r := by linarith
  have hpr : (p:ℝ) = m * r := by rw [hr]; field_simp
  rw [Real.rpow_def_of_pos (by linarith)]
  have hpos : 0 < Kcnt K * r ^ 9 := by positivity
  calc (Kcnt K * r ^ 9) ^ m = exp (log ((Kcnt K * r ^ 9) ^ m)) := (exp_log (by positivity)).symm
    _ ≤ _ := by
      apply exp_le_exp.2
      rw [log_pow, log_mul (by positivity) (by positivity), log_pow, log_Ebase K hK ha]
      have hL : 0 ≤ log (Kcnt K) := log_nonneg hK1
      have hLa : 0 ≤ log (a:ℝ) := log_nonneg hA
      have hlr : log r = log a + log (r / a) := by
        rw [← log_mul hApos.ne' (by positivity)]; congr 1; field_simp
      have hle := log_le_div_e (show 0 < r / a by positivity)
      have key : (1 / r) * (log (Kcnt K) + 9 * log r) ≤
          (1 / a) * (log (Kcnt K) + 9 / exp 1 + 9 * log a) := by
        have e1 : (1 / r) * (log (Kcnt K) + 9 * log a) ≤ (1 / a) * (log (Kcnt K) + 9 * log a) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact one_div_le_one_div_of_le hApos hra
        have e2 : (1 / r) * (9 * log (r / a)) ≤ (1 / a) * (9 / exp 1) := by
          have : (1 / r) * (9 * log (r / a)) ≤ (1 / r) * (9 * (r / a / exp 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          refine this.trans (le_of_eq ?_)
          field_simp
        have : (1 / r) * (log (Kcnt K) + 9 * log r) =
            (1 / r) * (log (Kcnt K) + 9 * log a) + (1 / r) * (9 * log (r / a)) := by
          rw [hlr]; ring
        rw [this]
        have : (1 / a : ℝ) * (log (Kcnt K) + 9 / exp 1 + 9 * log a) =
            (1 / a) * (log (Kcnt K) + 9 * log a) + (1 / a) * (9 / exp 1) := by ring
        rw [this]; linarith
      have : (m:ℝ) * (log (Kcnt K) + 9 * log r) = p * ((1 / r) * (log (Kcnt K) + 9 * log r)) := by
        rw [hpr]; field_simp
      push_cast
      rw [this, mul_comm (log (Kcnt K) + 9 / exp 1 + 9 * log a)]
      have : (p:ℝ) / a * (log (Kcnt K) + 9 / exp 1 + 9 * log a) =
          p * ((1 / a) * (log (Kcnt K) + 9 / exp 1 + 9 * log a)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left key (by positivity)

/-- **6.26**: `1 + #{p_0 ∈ [a,p]} · P_0(p) · (p/a) E^{p/a} ≤ (e a)^{C_invt p / a}`. -/
theorem recurrence_le (K : Consts) (hK : K.Ok) {a p : ℕ} (ha : 1 ≤ a) :
    1 + ((p + 1 - a : ℕ) : ℝ) * P0 K p * (((p : ℝ) / a) * Ebase K a ^ ((p : ℝ) / a)) ≤
      exp (Cinvt K * log (exp 1 * a) / a) ^ p := by
  have hK1 := Kcnt_ge_one K hK
  have hE1 := Ebase_ge_one K hK ha
  have hA : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hApos : (0:ℝ) < a := by linarith
  have hLa : 0 ≤ log (a:ℝ) := log_nonneg hA
  have hC15 : 15 ≤ Cinvt K := le_max_left _ _
  have hClog : log (exp 1 * a) = 1 + log a := by
    rw [log_mul (exp_pos 1).ne' hApos.ne', log_exp]
  have hCnn : 0 ≤ Cinvt K * log (exp 1 * a) / a := by
    rw [hClog]; positivity
  have hrhs : exp (Cinvt K * log (exp 1 * a) / a) ^ p =
      exp (Cinvt K * log (exp 1 * a) * ((p:ℝ) / a)) := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [hrhs]
  by_cases hpa : p < a
  · have : p + 1 - a = 0 := by omega
    rw [this, Nat.cast_zero]; simp only [zero_mul]
    have h0 : 0 ≤ Cinvt K * log (exp 1 * a) := by rw [hClog]; positivity
    rw [add_zero]; exact one_le_exp (mul_nonneg h0 (by positivity))
  have hpa' : a ≤ p := not_lt.1 hpa
  set Cr := 3 + K.Cres with hCr
  have hCr1 : 1 ≤ Cr := by have := hK.Cres_ge; linarith
  have hP1 : (1:ℝ) ≤ p := by exact_mod_cast ha.trans hpa'
  set u : ℝ := (p:ℝ) / a with hu
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hApos]; simp only [one_mul]; exact_mod_cast hpa'
  have hpu : (p:ℝ) = a * u := by rw [hu]; field_simp
  have hN : ((p + 1 - a : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : p + 1 - a ≤ p)
  have hP0 : P0 K p ≤ 32 * Cr * (p:ℝ) ^ 5 := by
    unfold P0
    have : (1 + (p:ℝ)) ^ 5 ≤ (2 * p) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
    rw [← hCr]
    have h2p : (2 * (p:ℝ)) ^ 5 = 32 * (p:ℝ) ^ 5 := by ring
    linarith [mul_le_mul_of_nonneg_left (this.trans_eq h2p) (by linarith : (0:ℝ) ≤ Cr)]
  have hEu1 : 1 ≤ Ebase K a ^ u := Real.one_le_rpow hE1 (by linarith)
  have hstep1 : ((p + 1 - a : ℕ) : ℝ) * P0 K p * (u * Ebase K a ^ u) ≤
      (p:ℝ) * (32 * Cr * (p:ℝ) ^ 5) * (u * Ebase K a ^ u) := by
    have h0 : (0:ℝ) ≤ P0 K p := by unfold P0; have := hK.Cres_ge; positivity
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul hN hP0 h0 (by positivity)
  -- the bound X^u
  set X : ℝ := (a:ℝ) ^ 6 * exp 7 * Ebase K a with hX
  have hX1 : 1 ≤ X := by
    have : (1:ℝ) ≤ (a:ℝ) ^ 6 := one_le_pow₀ hA
    have h7 : (1:ℝ) ≤ exp 7 := one_le_exp (by norm_num)
    rw [hX]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this h7) hE1
  have hXpos : 0 < X := by linarith
  have hu7 : u ^ 7 ≤ exp 7 ^ u := by
    rw [← Real.exp_mul, mul_comm 7 u]
    calc u ^ 7 ≤ exp u ^ 7 := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp u]) 7
      _ = exp (u * 7) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have ha6 : (a:ℝ) ^ 6 ≤ ((a:ℝ) ^ 6) ^ u := Real.self_le_rpow_of_one_le (one_le_pow₀ hA) hu1
  have hbound : (a:ℝ) ^ 6 * u ^ 7 * Ebase K a ^ u ≤ X ^ u := by
    rw [hX, Real.mul_rpow (by positivity) (by linarith), Real.mul_rpow (by positivity) (by positivity)]
    have hh : (a:ℝ) ^ 6 * u ^ 7 ≤ ((a:ℝ) ^ 6) ^ u * exp 7 ^ u :=
      mul_le_mul ha6 hu7 (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have hL1 : 1 + ((p + 1 - a : ℕ) : ℝ) * P0 K p * (u * Ebase K a ^ u) ≤ 33 * Cr * X ^ u := by
    have hXu1 : 1 ≤ X ^ u := Real.one_le_rpow hX1 (by linarith)
    have : (p:ℝ) * (32 * Cr * (p:ℝ) ^ 5) * (u * Ebase K a ^ u) =
        32 * Cr * ((a:ℝ) ^ 6 * u ^ 7 * Ebase K a ^ u) := by rw [hpu]; ring
    have h2 : 32 * Cr * ((a:ℝ) ^ 6 * u ^ 7 * Ebase K a ^ u) ≤ 32 * Cr * X ^ u :=
      mul_le_mul_of_nonneg_left hbound (by linarith)
    have h1 : 1 ≤ Cr * X ^ u := one_le_mul_of_one_le_of_one_le hCr1 hXu1
    linarith
  have hZ : 33 * Cr * X ^ u ≤ (33 * Cr * X) ^ u := by
    have h33 : 1 ≤ 33 * Cr := by linarith
    rw [Real.mul_rpow (by linarith) hXpos.le]
    exact mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le h33 hu1) (by positivity)
  have hlogZ : 33 * Cr * X ≤ exp (Cinvt K * log (exp 1 * a)) := by
    have hpos : 0 < 33 * Cr * X := by positivity
    have hlogX : log X = 6 * log a + 7 + log (Ebase K a) := by
      rw [hX, log_mul (by positivity) (by linarith), log_mul (by positivity) (by positivity),
        log_exp, log_pow]; push_cast; ring
    rw [← Real.log_le_iff_le_exp hpos, log_mul (by positivity) hXpos.ne', hlogX,
      log_Ebase K hK ha, hClog]
    have hc : 11 + log (33 * (3 + K.Cres) * Kcnt K) ≤ Cinvt K := le_max_right _ _
    have hlog : log (33 * (3 + K.Cres) * Kcnt K) = log (33 * Cr) + log (Kcnt K) := by
      rw [log_mul (by positivity) (by linarith)]
    have he : 9 / exp 1 ≤ 4 := by
      rw [div_le_iff₀ (exp_pos 1)]; have := Real.exp_one_gt_d9; linarith
    have h15 : 15 * log (a:ℝ) ≤ Cinvt K * log (a:ℝ) := mul_le_mul_of_nonneg_right hC15 hLa
    linarith
  calc _ ≤ 33 * Cr * X ^ u := hL1
    _ ≤ (33 * Cr * X) ^ u := hZ
    _ ≤ exp (Cinvt K * log (exp 1 * a)) ^ u := Real.rpow_le_rpow (by positivity) hlogZ (by linarith)
    _ = _ := by rw [← Real.exp_mul]

end PX.Count
