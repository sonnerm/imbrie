import Mathlib

/-! # Counting classes as a seed with a multiset of positioned children

A class at one rotation is a seed class and a multiset of positioned child
classes. Multisets are counted by a generating function, so no factorial of
the number of children appears. The count of classes of order `n` stays
exponential in `n` uniformly in the rotation when the per-rotation rates are
summable.
-/

noncomputable section
namespace ImbrieModel.GraphMultisetCount
open Finset

/-- Multiplicity functions on a finite set of types with total order `m`.
Each multiplicity is at most `m` because every type has order at least one. -/
def multisets {τ : Type*} [Fintype τ] [DecidableEq τ] (d : τ → ℕ) (m : ℕ) :
    Finset (τ → ℕ) :=
  (Fintype.piFinset fun _ : τ => range (m+1)).filter fun μ => ∑ t, μ t * d t = m

private theorem geom_le {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (N : ℕ) :
    ∑ j ∈ range N, r^j ≤ (1-r)⁻¹ :=
  ((summable_geometric_of_lt_one r0 r1).sum_le_tsum _ fun _ _ => by positivity).trans_eq
    (tsum_geometric_of_lt_one r0 r1)

/-- The generating function bound for the number of multisets. -/
theorem multiset_count {τ : Type*} [Fintype τ] [DecidableEq τ] (d : τ → ℕ) (m : ℕ) {x : ℝ}
    (x0 : 0 < x) (x1 : x < 1) (pos : ∀ t, 1 ≤ d t) :
    ((multisets d m).card : ℝ) * x^m ≤ ∏ t, (1 - x^(d t))⁻¹ := by
  have r1 (t : τ) : x^(d t) < 1 := pow_lt_one₀ x0.le x1 (by have := pos t; omega)
  calc
    ((multisets d m).card : ℝ) * x^m = ∑ _μ ∈ multisets d m, x^m := by
      rw [sum_const, nsmul_eq_mul]
    _ = ∑ μ ∈ multisets d m, ∏ t, (x^(d t))^(μ t) := by
      apply sum_congr rfl
      intro μ hμ
      have total := (mem_filter.mp hμ).2
      calc
        x^m = x^(∑ t, μ t * d t) := by rw [total]
        _ = ∏ t, x^(μ t * d t) := (prod_pow_eq_pow_sum ..).symm
        _ = _ := by
          apply prod_congr rfl
          intro t _
          rw [← pow_mul, Nat.mul_comm]
    _ ≤ ∑ μ ∈ Fintype.piFinset fun _ : τ => range (m+1), ∏ t, (x^(d t))^(μ t) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ =>
        prod_nonneg fun _ _ => by positivity
    _ = ∏ t, ∑ j ∈ range (m+1), (x^(d t))^j :=
      (prod_univ_sum (fun _ : τ => range (m+1)) fun t j => (x^(d t))^j).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun t _ => sum_nonneg fun _ _ => by positivity)
      fun t _ => geom_le (by positivity) (r1 t) _

/-- A product of geometric factors with small ratios. -/
theorem prod_inv_le_exp {τ : Type*} [Fintype τ] (y : τ → ℝ) (h0 : ∀ t, 0 ≤ y t)
    (h : ∀ t, y t ≤ 1/2) : ∏ t, (1 - y t)⁻¹ ≤ Real.exp (2 * ∑ t, y t) := by
  rw [mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun t _ => inv_nonneg.mpr (by linarith [h t]))
  intro t _
  have pos : 0 < 1 - y t := by linarith [h t]
  rw [inv_le_iff_one_le_mul₀ pos]
  have e := Real.add_one_le_exp (2 * y t)
  nlinarith [h0 t, h t, mul_nonneg (h0 t) (sub_nonneg.mpr (h t))]

/-- Types are positioned child classes. At most `T a^k` of them have order
`k`, and each has order at least `ℓ`. With `x = e^{-s}/a` the number of
multisets of total order `m` is at most `a^m e^{sm}` times a factor whose
exponent is the tail of a geometric series in `e^{-s}`. -/
theorem multiset_count_band {τ : Type*} [Fintype τ] [DecidableEq τ] (d : τ → ℕ) (m ℓ : ℕ)
    {a s T : ℝ} (a2 : 2 ≤ a) (s0 : 0 < s) (T0 : 0 ≤ T) (hℓ : 1 ≤ ℓ)
    (band : ∀ t, ℓ ≤ d t)
    (types : ∀ k, ((univ.filter fun t => d t = k).card : ℝ) ≤ T*a^k) :
    ((multisets d m).card : ℝ) ≤
      a^m * Real.exp (s*m) * Real.exp (2*T*(Real.exp (-s*ℓ)/(1-Real.exp (-s)))) := by
  let q := Real.exp (-s)
  have q0 : 0 < q := Real.exp_pos _
  have q1 : q < 1 := by
    have h := Real.exp_lt_exp.mpr (show -s < 0 by linarith)
    rwa [Real.exp_zero] at h
  have a0 : 0 < a := by linarith
  let x := q/a
  have x0 : 0 < x := div_pos q0 a0
  have xhalf : x ≤ 1/2 := by
    dsimp [x]
    rw [div_le_iff₀ a0]
    linarith
  have x1 : x < 1 := by linarith
  have pos (t : τ) : 1 ≤ d t := hℓ.trans (band t)
  have small (t : τ) : x^(d t) ≤ 1/2 :=
    (pow_le_pow_of_le_one x0.le x1.le (pos t)).trans (by simpa using xhalf)
  have h1 := multiset_count d m x0 x1 pos
  have h2 := prod_inv_le_exp (fun t => x^(d t)) (fun t => by positivity) small
  -- the sum over types, grouped by order
  let D := (univ : Finset τ).image d
  have tail : ∑ t, x^(d t) ≤ T*(q^ℓ/(1-q)) := by
    have fib : ∑ t, x^(d t) = ∑ k ∈ D, ((univ.filter fun t => d t = k).card : ℝ) * x^k := by
      rw [← sum_fiberwise_of_maps_to (g := d) (t := D) fun t _ => mem_image_of_mem d (mem_univ t)]
      apply sum_congr rfl
      intro k _
      rw [sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2], sum_const, nsmul_eq_mul]
    rw [fib]
    have each (k : ℕ) (hk : k ∈ D) :
        ((univ.filter fun t => d t = k).card : ℝ) * x^k ≤ T*q^k := by
      calc
        _ ≤ (T*a^k)*x^k := mul_le_mul_of_nonneg_right (types k) (by positivity)
        _ = T*q^k := by dsimp [x]; rw [div_pow]; field_simp
    have lower (k : ℕ) (hk : k ∈ D) : ℓ ≤ k := by
      obtain ⟨t, _, rfl⟩ := mem_image.mp hk
      exact band t
    obtain ⟨M, hM⟩ : ∃ M, ∀ k ∈ D, k < M := ⟨D.sup id + 1, fun k hk =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩
    have sub : D ⊆ Ico ℓ M := fun k hk => mem_Ico.mpr ⟨lower k hk, hM k hk⟩
    have shift : ∑ k ∈ Ico ℓ M, q^k ≤ q^ℓ * (1-q)⁻¹ := by
      rw [sum_Ico_eq_sum_range]
      calc
        _ = q^ℓ * ∑ j ∈ range (M-ℓ), q^j := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => pow_add ..
        _ ≤ _ := mul_le_mul_of_nonneg_left (geom_le q0.le q1 _) (by positivity)
    calc
      _ ≤ ∑ k ∈ D, T*q^k := sum_le_sum each
      _ ≤ ∑ k ∈ Ico ℓ M, T*q^k :=
        sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
      _ = T * ∑ k ∈ Ico ℓ M, q^k := (mul_sum ..).symm
      _ ≤ T*(q^ℓ*(1-q)⁻¹) := mul_le_mul_of_nonneg_left shift T0
      _ = _ := by ring
  have xm : 0 < x^m := pow_pos x0 m
  have inv : (x^m)⁻¹ = a^m * Real.exp (s*m) := by
    dsimp [x, q]
    rw [div_pow, inv_div, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  have qℓ : q^ℓ = Real.exp (-s*ℓ) := by
    dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  calc
    ((multisets d m).card : ℝ) = ((multisets d m).card * x^m) * (x^m)⁻¹ := by
      field_simp
    _ ≤ Real.exp (2 * ∑ t, x^(d t)) * (x^m)⁻¹ :=
      mul_le_mul_of_nonneg_right (h1.trans h2) (inv_nonneg.mpr xm.le)
    _ ≤ Real.exp (2*(T*(q^ℓ/(1-q)))) * (x^m)⁻¹ := by
      gcongr
    _ = _ := by rw [inv, qℓ]; dsimp only [q]; ring_nf

/-- The same bound inside a vertex of total order `n`, where a child of
order `k` has at most `c n` translations and `K a^k` classes. -/
theorem multiset_count_vertex {τ : Type*} [Fintype τ] [DecidableEq τ] (d : τ → ℕ) (m ℓ n : ℕ)
    {a s c K : ℝ} (a2 : 2 ≤ a) (s0 : 0 < s) (c0 : 0 ≤ c) (K0 : 0 ≤ K) (hℓ : 1 ≤ ℓ)
    (band : ∀ t, ℓ ≤ d t)
    (types : ∀ k, ((univ.filter fun t => d t = k).card : ℝ) ≤ (c*n*K)*a^k) :
    ((multisets d m).card : ℝ) ≤ a^m * Real.exp (s*m) *
      Real.exp ((2*c*K*(Real.exp (-s*ℓ)/(1-Real.exp (-s))))*n) := by
  have h := multiset_count_band d m ℓ a2 s0 (T := c*n*K) (by positivity) hℓ band types
  refine h.trans_eq ?_
  congr 2
  ring

/-- The polynomial prefactor of one rotation is absorbed when `s² ℓ ≥ 1`. -/
theorem grow_of_sq {s : ℝ} {ℓ n : ℕ} (s0 : 0 ≤ s) (hℓ : 1 ≤ ℓ) (rate : 1 ≤ s^2*ℓ)
    (large : 2*ℓ ≤ n) : (n : ℝ) ≤ Real.exp (s*n) := by
  have ℓ0 : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have nℓ : (2:ℝ)*ℓ ≤ n := by exact_mod_cast large
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have u0 : 0 ≤ s*n := mul_nonneg s0 n0
  have quad := Real.quadratic_le_exp_of_nonneg u0
  have key : 2*(n:ℝ) ≤ (s*n)^2 := by
    have h1 : (n:ℝ)^2 ≤ (s*n)^2*ℓ := by
      calc (n:ℝ)^2 = 1*(n:ℝ)^2 := (one_mul _).symm
        _ ≤ (s^2*ℓ)*(n:ℝ)^2 := mul_le_mul_of_nonneg_right rate (sq_nonneg _)
        _ = _ := by ring
    have h2 : 2*(n:ℝ)*ℓ ≤ (n:ℝ)^2 := by nlinarith
    exact le_of_mul_le_mul_right (h2.trans h1) ℓ0
  linarith

/-- One rotation of the count. A new class of order `n ≥ 2ℓ` is a seed of
order `b` and a multiset of children of total order `n-b`. -/
theorem class_count_step (N N' : ℕ → ℝ) {K a s ρ : ℝ} {ℓ : ℕ} (K0 : 0 ≤ K) (a1 : 1 ≤ a)
    (s0 : 0 ≤ s) (ρ0 : 0 ≤ ρ) (hℓ : 1 ≤ ℓ)
    (old : ∀ n, N n ≤ K*a^n)
    (grow : ∀ n : ℕ, 2*ℓ ≤ n → (n : ℝ) ≤ Real.exp (s*n))
    (new : ∀ n, N' n ≤ N n + if 2*ℓ ≤ n then
      ∑ b ∈ range n, N b * (a^(n-b) * Real.exp (s*((n-b : ℕ) : ℝ)) * Real.exp (ρ*n)) else 0) :
    ∀ n, N' n ≤ K*(a*Real.exp (2*s + ρ + Real.log 2/ℓ))^n := by
  intro n
  have a0 : 0 < a := by linarith
  have ℓ0 : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have e1 : 1 ≤ Real.exp (2*s + ρ + Real.log 2/ℓ) :=
    Real.one_le_exp (by have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2); positivity)
  have mono : K*a^n ≤ K*(a*Real.exp (2*s + ρ + Real.log 2/ℓ))^n := by
    rw [mul_pow]
    have : (1:ℝ) ≤ (Real.exp (2*s + ρ + Real.log 2/ℓ))^n := one_le_pow₀ e1
    nlinarith [mul_nonneg K0 (pow_nonneg a0.le n)]
  refine (new n).trans ?_
  split_ifs with large
  · have term (b : ℕ) (hb : b ∈ range n) :
        N b * (a^(n-b) * Real.exp (s*((n-b : ℕ) : ℝ)) * Real.exp (ρ*n)) ≤
          K*a^n * Real.exp (s*n) * Real.exp (ρ*n) := by
      have le : b ≤ n := (mem_range.mp hb).le
      have es : Real.exp (s*((n-b : ℕ) : ℝ)) ≤ Real.exp (s*n) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le n b) s0)
      calc
        _ ≤ (K*a^b) * (a^(n-b) * Real.exp (s*n) * Real.exp (ρ*n)) := by
          gcongr
          · exact old b
        _ = _ := by
          rw [show K*a^n = K*(a^b*a^(n-b)) by rw [← pow_add, Nat.add_sub_cancel' le]]
          ring
    have total : ∑ b ∈ range n, N b * (a^(n-b) * Real.exp (s*((n-b : ℕ) : ℝ)) * Real.exp (ρ*n)) ≤
        n * (K*a^n * Real.exp (s*n) * Real.exp (ρ*n)) :=
      (sum_le_sum term).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul])
    have X0 : 0 ≤ K*a^n * Real.exp (s*n) * Real.exp (ρ*n) := by positivity
    have two : (2:ℝ) ≤ Real.exp (Real.log 2/ℓ*n) := by
      have : Real.log 2 ≤ Real.log 2/ℓ*n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ℓ0]
        have ln : (ℓ:ℝ) ≤ n := by exact_mod_cast (by omega : ℓ ≤ n)
        exact mul_le_mul_of_nonneg_left ln (Real.log_nonneg (by norm_num))
      calc (2:ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ _ := Real.exp_le_exp.mpr this
    have big : (1:ℝ) ≤ Real.exp (s*n) * Real.exp (s*n) * Real.exp (ρ*n) := by
      have h1 := Real.one_le_exp (mul_nonneg s0 (Nat.cast_nonneg n))
      have h2 := Real.one_le_exp (mul_nonneg ρ0 (Nat.cast_nonneg n))
      nlinarith [mul_le_mul h1 h1 zero_le_one (by positivity : (0:ℝ) ≤ Real.exp (s*n))]
    have target : (a*Real.exp (2*s + ρ + Real.log 2/ℓ))^n =
        a^n * (Real.exp (s*n) * Real.exp (s*n) * Real.exp (ρ*n) * Real.exp (Real.log 2/ℓ*n)) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    rw [target]
    have Y0 : 0 ≤ K*a^n := by positivity
    have W0 : 0 ≤ Real.exp (s*n) * Real.exp (s*n) * Real.exp (ρ*n) := by positivity
    calc
      _ ≤ K*a^n + n * (K*a^n * Real.exp (s*n) * Real.exp (ρ*n)) := add_le_add (old n) total
      _ ≤ K*a^n + Real.exp (s*n) * (K*a^n * Real.exp (s*n) * Real.exp (ρ*n)) := by
        gcongr
        exact grow n large
      _ = K*a^n * (1 + Real.exp (s*n) * Real.exp (s*n) * Real.exp (ρ*n)) := by ring
      _ ≤ K*a^n * (2 * (Real.exp (s*n) * Real.exp (s*n) * Real.exp (ρ*n))) := by
        gcongr
        linarith
      _ ≤ K*a^n * (Real.exp (Real.log 2/ℓ*n) *
          (Real.exp (s*n) * Real.exp (s*n) * Real.exp (ρ*n))) := by
        gcongr
      _ = _ := by ring
  · rw [add_zero]
    exact (old n).trans mono

/-- All rotations. `rate k` is the base after `k` rotations. If the sum of
the per-rotation exponents stays below `σ`, the count of classes of order `n`
is at most `K (a e^σ)^n` at every rotation. -/
theorem class_count (N : ℕ → ℕ → ℝ) (ℓ : ℕ → ℕ) (s ρ : ℕ → ℝ) {K a σ : ℝ}
    (K0 : 0 ≤ K) (a1 : 1 ≤ a) (s0 : ∀ k, 0 ≤ s k) (ρ0 : ∀ k, 0 ≤ ρ k) (hℓ : ∀ k, 1 ≤ ℓ k)
    (init : ∀ n, N 0 n ≤ K*a^n)
    (grow : ∀ k, ∀ n : ℕ, 2*ℓ k ≤ n → (n : ℝ) ≤ Real.exp (s k*n))
    (step : ∀ k n, N (k+1) n ≤ N k n + if 2*ℓ k ≤ n then
      ∑ b ∈ range n, N k b * ((a*Real.exp (∑ j ∈ range k, (2*s j + ρ j + Real.log 2/ℓ j)))^(n-b) *
        Real.exp (s k*((n-b : ℕ) : ℝ)) * Real.exp (ρ k*n)) else 0)
    (total : ∀ k, ∑ j ∈ range k, (2*s j + ρ j + Real.log 2/ℓ j) ≤ σ) :
    ∀ k n, N k n ≤ K*(a*Real.exp σ)^n := by
  have τ0 (j : ℕ) : 0 ≤ 2*s j + ρ j + Real.log 2/ℓ j := by
    have := s0 j; have := ρ0 j
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    positivity
  have exact (k : ℕ) : ∀ n, N k n ≤
      K*(a*Real.exp (∑ j ∈ range k, (2*s j + ρ j + Real.log 2/ℓ j)))^n := by
    induction k with
    | zero => simpa using init
    | succ k ih =>
      have base : 1 ≤ a*Real.exp (∑ j ∈ range k, (2*s j + ρ j + Real.log 2/ℓ j)) :=
        one_le_mul_of_one_le_of_one_le a1 (Real.one_le_exp (sum_nonneg fun j _ => τ0 j))
      have h := class_count_step (N k) (N (k+1)) K0 base (s0 k) (ρ0 k) (hℓ k) ih
        (grow k) (step k)
      intro n
      have e : Real.exp (∑ j ∈ range (k+1), (2*s j + ρ j + Real.log 2/ℓ j)) =
          Real.exp (∑ j ∈ range k, (2*s j + ρ j + Real.log 2/ℓ j)) *
            Real.exp (2*s k + ρ k + Real.log 2/ℓ k) := by
        rw [sum_range_succ, Real.exp_add]
      refine (h n).trans_eq ?_
      rw [e, mul_assoc]
  intro k n
  refine (exact k n).trans ?_
  have a0 : 0 ≤ a := by linarith
  gcongr
  exact total k

end ImbrieModel.GraphMultisetCount
