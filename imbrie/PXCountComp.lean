import imbrie.PXCountDefs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real

/-! # PXCount · compositions (6.23): counting and AM–GM on the recursion `comp` -/

open Finset Real

noncomputable section
namespace PX.Count

theorem comp_nonneg {h : ℕ → ℝ} (hh : ∀ q, 0 ≤ h q) (m P : ℕ) : 0 ≤ comp h m P := by
  induction m generalizing P with
  | zero => simp only [comp]; split_ifs <;> norm_num
  | succ m ih =>
    simp only [comp]
    exact Finset.sum_nonneg fun q _ => mul_nonneg (hh q) (ih _)

theorem comp_mono {h h' : ℕ → ℝ} (hh : ∀ q, 0 ≤ h q) (hle : ∀ q, h q ≤ h' q) (m P : ℕ) :
    comp h m P ≤ comp h' m P := by
  induction m generalizing P with
  | zero => simp [comp]
  | succ m ih =>
    simp only [comp]
    exact Finset.sum_le_sum fun q _ =>
      mul_le_mul (hle q) (ih _) (comp_nonneg hh _ _) ((hh q).trans (hle q))

theorem comp_smul (c : ℝ) (h : ℕ → ℝ) (m P : ℕ) :
    comp (fun q => c * h q) m P = c ^ m * comp h m P := by
  induction m generalizing P with
  | zero => simp [comp]
  | succ m ih =>
    simp only [comp, ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring

theorem comp_eq_zero_of_lt {h : ℕ → ℝ} {a : ℕ} (hh : ∀ q, q < a → h q = 0) {m P : ℕ}
    (hP : P < m * a) : comp h m P = 0 := by
  induction m generalizing P with
  | zero => simp at hP
  | succ m ih =>
    simp only [comp]
    refine Finset.sum_eq_zero fun q hq0 => ?_
    have hqP := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq0)
    by_cases hq : q < a
    · rw [hh q hq, zero_mul]
    · rw [ih (by rw [Nat.succ_mul] at hP; omega), mul_zero]

lemma bern_aux (m : ℕ) (P : ℝ) (hP : 0 ≤ P) :
    P ^ (m + 1) + (m + 1) * P ^ m ≤ (P + 1) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 0 ≤ P ^ m := pow_nonneg hP m
    have h2 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    calc P ^ (m + 1 + 1) + ((m + 1 : ℕ) + 1) * P ^ (m + 1)
        ≤ (P + 1) * (P ^ (m + 1) + (m + 1) * P ^ m) := by
          push_cast
          rw [pow_succ P (m + 1), pow_succ P m]
          nlinarith [mul_nonneg hP h1, mul_nonneg (mul_nonneg hP h1) hP, mul_nonneg h2 (mul_nonneg hP h1)]
      _ ≤ (P + 1) * (P + 1) ^ (m + 1) := by
          apply mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (P + 1) ^ (m + 1 + 1) := by ring

lemma sum_pow_le (m P : ℕ) :
    ((m : ℝ) + 1) * ∑ j ∈ range P, (j : ℝ) ^ m ≤ (P : ℝ) ^ (m + 1) := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [Finset.sum_range_succ, mul_add]
    have := bern_aux m (P : ℝ) (Nat.cast_nonneg P)
    push_cast
    linarith

theorem comp_one_le (m P : ℕ) :
    comp (fun q => if 1 ≤ q then (1 : ℝ) else 0) m P ≤ (P : ℝ) ^ m / m.factorial := by
  induction m generalizing P with
  | zero => simp only [comp]; split_ifs <;> simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos P with rfl | hP
    · simp [comp]
    have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have e : comp (fun q => if 1 ≤ q then (1 : ℝ) else 0) (m + 1) P
        = ∑ j ∈ range P, comp (fun q => if 1 ≤ q then (1 : ℝ) else 0) m j := by
      rw [comp, Finset.sum_range_succ']
      have h1 : ∀ q : ℕ, (if 1 ≤ q + 1 then (1 : ℝ) else 0) = 1 := fun q => by simp
      have h0 : (if 1 ≤ 0 then (1 : ℝ) else 0) = 0 := by simp
      simp only [h1, one_mul, h0, zero_mul, add_zero]
      rw [← Finset.sum_range_reflect (fun j => comp (fun q => if 1 ≤ q then (1 : ℝ) else 0) m j) P]
      refine Finset.sum_congr rfl fun q hq => ?_
      have := Finset.mem_range.1 hq
      congr 1
      omega
    rw [e]
    calc ∑ j ∈ range P, comp (fun q => if 1 ≤ q then (1 : ℝ) else 0) m j
        ≤ ∑ j ∈ range P, (j : ℝ) ^ m / m.factorial :=
          Finset.sum_le_sum fun j _ => ih j
      _ = (∑ j ∈ range P, (j : ℝ) ^ m) / m.factorial := by rw [Finset.sum_div]
      _ ≤ (P : ℝ) ^ (m + 1) / (m + 1).factorial := by
          have := sum_pow_le m P
          rw [Nat.factorial_succ, Nat.cast_mul, div_le_div_iff₀ hfac (by positivity)]
          push_cast at this ⊢
          nlinarith

/-- two-block AM–GM -/
lemma amgm_aux (m : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ^ m ≤ ((x + m * y) / (m + 1)) ^ (m + 1) := by
  rcases hy.eq_or_lt with rfl | hy
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simp only [mul_zero, add_zero, zero_pow hm.ne', mul_zero]
      positivity
  have hm : (0 : ℝ) < m + 1 := by positivity
  set s := (x + m * y) / (m + 1) with hs
  have hs0 : 0 ≤ s := by positivity
  have hb := one_add_mul_le_pow (a := s / y - 1) (by
    have : 0 ≤ s / y := by positivity
    linarith) (m + 1)
  have key : (1 : ℝ) + ((m + 1 : ℕ) : ℝ) * (s / y - 1) = x / y := by
    rw [hs]; push_cast; field_simp; ring
  rw [key] at hb
  have : (1 + (s / y - 1)) = s / y := by ring
  rw [this, div_pow, le_div_iff₀ (pow_pos hy _)] at hb
  have : x / y * y ^ (m + 1) = x * y ^ m := by rw [pow_succ]; field_simp
  linarith

theorem comp_pow_le (k m P : ℕ) :
    comp (fun q => if 1 ≤ q then (q : ℝ) ^ k else 0) m P ≤
      ((P : ℝ) / m) ^ (k * m) * comp (fun q => if 1 ≤ q then (1 : ℝ) else 0) m P := by
  induction m generalizing P with
  | zero => simp [comp]
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have e : ∀ h : ℕ → ℝ, comp h 1 P = h P := by
        intro h
        simp only [comp]
        rw [Finset.sum_eq_single P]
        · simp
        · intro q hq hne
          have := Finset.mem_range.1 hq
          have : P - q ≠ 0 := by omega
          simp [this]
        · intro h; simp at h
      rw [e, e]
      by_cases hP : 1 ≤ P <;> simp [hP]
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    simp only [comp]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hqP : q ≤ P := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)
    by_cases h1 : 1 ≤ q
    · simp only [h1, ite_true, one_mul]
      have hN := comp_nonneg (h := fun q => if 1 ≤ q then (1 : ℝ) else 0)
        (fun q => by split_ifs <;> norm_num) m (P - q)
      have step : (q : ℝ) ^ k * comp (fun q => if 1 ≤ q then (q : ℝ) ^ k else 0) m (P - q)
          ≤ (q : ℝ) ^ k * (((P - q : ℕ) : ℝ) / m) ^ (k * m) *
            comp (fun q => if 1 ≤ q then (1 : ℝ) else 0) m (P - q) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih _) (by positivity)
      refine step.trans ?_
      have hAM := amgm_aux m (q : ℝ) (((P - q : ℕ) : ℝ) / m) (Nat.cast_nonneg _) (by positivity)
      have hcast : (q : ℝ) + m * (((P - q : ℕ) : ℝ) / m) = P := by
        rw [mul_div_cancel₀ _ hmR.ne', Nat.cast_sub hqP]; ring
      rw [hcast] at hAM
      have this : (q : ℝ) ^ k * (((P - q : ℕ) : ℝ) / m) ^ (k * m)
          ≤ ((P : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (k * (m + 1)) := by
        calc (q : ℝ) ^ k * (((P - q : ℕ) : ℝ) / m) ^ (k * m)
            = ((q : ℝ) * (((P - q : ℕ) : ℝ) / m) ^ m) ^ k := by
              rw [mul_pow, ← pow_mul, mul_comm m k]
          _ ≤ (((P : ℝ) / ((m : ℝ) + 1)) ^ (m + 1)) ^ k :=
              pow_le_pow_left₀ (by positivity) hAM k
          _ = ((P : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (k * (m + 1)) := by
              rw [← pow_mul, mul_comm (m + 1) k]; push_cast; rfl
      exact mul_le_mul_of_nonneg_right this hN
    · simp [h1]

theorem Psh_le (K : Consts) (hK : K.Ok) {q : ℕ} (hq : 1 ≤ q) :
    Psh K q ≤ Kp K * (q : ℝ) ^ 6 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hC : (1 : ℝ) ≤ K.Cph := by exact_mod_cast hK.Cph_pos
  have hKe : (1 : ℝ) ≤ K.Ke := by exact_mod_cast hK.Ke_pos
  have hKs := hK.Ksh_ge
  have h1 : ((q : ℝ) + 1) ^ 4 ≤ 16 * (q : ℝ) ^ 4 := by
    have : (q : ℝ) + 1 ≤ 2 * q := by linarith
    calc ((q : ℝ) + 1) ^ 4 ≤ (2 * q) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
      _ = 16 * (q : ℝ) ^ 4 := by ring
  have h2 : (2 * (K.Cph : ℝ) * q + 1) ^ 2 ≤ 9 * (K.Cph : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
    have : 2 * (K.Cph : ℝ) * q + 1 ≤ 3 * K.Cph * q := by nlinarith
    calc (2 * (K.Cph : ℝ) * q + 1) ^ 2 ≤ (3 * K.Cph * q) ^ 2 :=
          pow_le_pow_left₀ (by positivity) this 2
      _ = 9 * (K.Cph : ℝ) ^ 2 * (q : ℝ) ^ 2 := by ring
  unfold Psh Kp
  have hpos : 0 ≤ K.Ksh * K.Ke := by positivity
  calc K.Ksh * K.Ke * ((q : ℝ) + 1) ^ 4 * (2 * K.Cph * q + 1) ^ 2
      = (K.Ksh * K.Ke) * ((((q : ℝ) + 1) ^ 4) * (2 * K.Cph * q + 1) ^ 2) := by ring
    _ ≤ (K.Ksh * K.Ke) * ((16 * (q : ℝ) ^ 4) * (9 * (K.Cph : ℝ) ^ 2 * (q : ℝ) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hpos
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 144 * K.Ksh * K.Ke * (K.Cph : ℝ) ^ 2 * (q : ℝ) ^ 6 := by ring

lemma hword_le (K : Consts) (hK : K.Ok) {a : ℕ} (ha : 1 ≤ a) (p q : ℕ) :
    hword K a p q ≤ (20 * K.s * K.Cph * Kp K * p) * (if 1 ≤ q then (q : ℝ) ^ 7 else 0) := by
  unfold hword
  split_ifs with h1 h2 h2
  · have hq : 1 ≤ q := ha.trans h1
    have := Psh_le K hK hq
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hc : (0 : ℝ) ≤ 10 * K.s * p * (2 * K.Cph * q) := by positivity
    calc (10 * K.s * p : ℝ) * (2 * K.Cph * q) * Psh K q
        ≤ (10 * K.s * p : ℝ) * (2 * K.Cph * q) * (Kp K * (q : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_left this hc
      _ = _ := by ring
  · exact absurd (ha.trans h1) h2
  · have : 0 ≤ Kp K := by unfold Kp; have := hK.Ksh_ge; positivity
    positivity
  · simp

/-- **6.23**: for a word of final grade `≤ p` with `m ≥ 1` shells of total grade `P ≤ p`:
`c_m Σ_{compositions} ∏ h_p(q_i) ≤ (K_cnt (p/m)^9)^m`. -/
theorem word_term_le (K : Consts) (hK : K.Ok) {a p P m : ℕ} (ha : 1 ≤ a) (hP : P ≤ p)
    (hm : 1 ≤ m) :
    (2 : ℝ) ^ m / m.factorial * comp (hword K a p) m P ≤ (Kcnt K * ((p : ℝ) / m) ^ 9) ^ m := by
  set κ : ℝ := 20 * K.s * K.Cph * Kp K with hκ
  have hKp : 0 ≤ Kp K := by unfold Kp; have := hK.Ksh_ge; positivity
  have hκ0 : 0 ≤ κ := by positivity
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hh0 : ∀ q, 0 ≤ hword K a p q := by
    intro q
    unfold hword
    have := hK.Ksh_ge
    have : 0 ≤ Psh K q := by unfold Psh; positivity
    split_ifs <;> positivity
  have h1 : comp (hword K a p) m P ≤
      comp (fun q => (κ * p) * (if 1 ≤ q then (q : ℝ) ^ 7 else 0)) m P :=
    comp_mono hh0 (fun q => by
      have := hword_le K hK ha p q
      simpa [hκ, mul_assoc] using this) m P
  rw [comp_smul] at h1
  have h2 := comp_pow_le 7 m P
  have h3 := comp_one_le m P
  have hN0 := comp_nonneg (h := fun q => if 1 ≤ q then (1 : ℝ) else 0)
    (fun q => by split_ifs <;> norm_num) m P
  have hC0 := comp_nonneg (h := fun q => if 1 ≤ q then (q : ℝ) ^ 7 else 0)
    (fun q => by split_ifs <;> positivity) m P
  set r : ℝ := (p : ℝ) / m with hr
  have hr0 : 0 ≤ r := by positivity
  have hpr : (p : ℝ) = r * m := by rw [hr]; field_simp
  have hPp : (P : ℝ) ≤ p := by exact_mod_cast hP
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hPm : (P : ℝ) / m ≤ r := by rw [hr]; gcongr
  -- bound on comp
  have h4 : comp (hword K a p) m P ≤
      (κ * p) ^ m * (r ^ (7 * m) * ((r * m) ^ m / m.factorial)) := by
    refine h1.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine h2.trans ?_
    have e1 : ((P : ℝ) / m) ^ (7 * m) ≤ r ^ (7 * m) := pow_le_pow_left₀ (by positivity) hPm _
    have e2 : (P : ℝ) ^ m / m.factorial ≤ (r * m) ^ m / m.factorial := by
      rw [← hpr]; gcongr
    calc ((P : ℝ) / m) ^ (7 * m) *
          comp (fun q => if 1 ≤ q then (1 : ℝ) else 0) m P
        ≤ r ^ (7 * m) * ((P : ℝ) ^ m / m.factorial) :=
          mul_le_mul e1 h3 hN0 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left e2 (by positivity)
  have h5 : (m : ℝ) ^ m / m.factorial ≤ (exp 1) ^ m := by
    have := Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m
    have e : exp (m : ℝ) = exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
    exact this.trans_eq e
  have hKc : Kcnt K = 2 * κ * exp 1 ^ 2 := by
    unfold Kcnt; rw [hκ]; unfold Kp; ring
  have hE : 0 ≤ exp 1 := (Real.exp_pos 1).le
  calc (2 : ℝ) ^ m / m.factorial * comp (hword K a p) m P
      ≤ (2 : ℝ) ^ m / m.factorial *
          ((κ * p) ^ m * (r ^ (7 * m) * ((r * m) ^ m / m.factorial))) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (2 * κ * r ^ 9) ^ m * (((m : ℝ) ^ m / m.factorial) ^ 2) := by
        clear_value κ r
        rw [hpr]
        simp only [mul_pow, div_pow]
        field_simp
        ring
    _ ≤ (2 * κ * r ^ 9) ^ m * (((exp 1) ^ m) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) h5 2
    _ = (Kcnt K * r ^ 9) ^ m := by
        rw [hKc, ← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]
        congr 1
        ring

end PX.Count
