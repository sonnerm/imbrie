import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # QCBudArith · the arithmetic of the constant budget R3 (task QCBud; Mathlib only)

The later-clock core rows (`QUFin.LateCoreBoxStmt`, `QUO2a.FrozenCoreStmt`) read the run constants
`(b̃, τ)` only through the **rate base** `b̃^τ`, and `QPDRL.RunConstStmt` pins it: `b̃^τ ≤ ε^{δ + κ_B}`.
The frame term of the frozen-frame route (records created before a birth of tag `m` and carried as
`T g T*`) is `≈ A · w^{m+1} · ε^{-λ m}`, `w` the base of the bound on the mass of those records,
`λ = κ_B + θ_N (+ ϑ)` (gap `ε^{κ_B m}`, dimension factor `2^{108 m} = ε^{-θ_N m}`, clock factors), `A = 6/τ₀`.

Two exponents, not one: the **weight exponent** `u` (`w = ε^u`) and the **rate exponent** `r = δ + κ_B`.

* `rate_eq`: `(ε^{r/τ})^{τ m} = ε^{r m}`: at fixed `δ` every `(b̃, τ)` gives the same statement.
* `core_term_le`: if `r + λ ≤ u` and `A ε^u ≤ 1`, the frame term is below the core budget `ε^{r m}` at
  every tag `m ≥ 0`.
* `core_term_gt`: if `u < r + λ` (in particular one base for weights and rate, `u = r`, `λ > 0`), the frame
  term exceeds the budget at all large tags, whatever `A > 0`.
* `geom_tail`, `sum_terms_le`, `core_closure`, `free_closure`: the sums over the frozen births (tags in a
  finite set of naturals, at most `ν` births per tag).
* `small_tag_gt`: a frozen birth of tag `mb` below the row's tag `m` exceeds `ε^{r m}` as soon as
  `a + u (mb + 1) − λ mb < r m` (`A = ε^a`): a condition on TAGS that no choice of constants removes.
* `r3_iff`, `r3_tau_one_fails`, `r3_half`, `r3_delta_half`, `delta_max`: the condition in the variables
  `(δ, τ)` of `RunConstStmt`, with the numbers of `QUConst.qStar` (`κ_B = 2.5·10⁻⁶`).
* `two_rpow_eq`, `thetaN_le`, `two_rpow_le`: the dimension factor `2^{108 m}` as `ε^{-θ_N m}`.
* `eDR` (copy of `QPDRA.eDR`), `eDR_mono`, `eDR_one`, `eDR_half`: the cut of DR in `εX3`.
-/

set_option autoImplicit false

noncomputable section

namespace QCBudArith

/-! ## 1. The rate base -/

/-- `(ε^{r/τ})^{τ m} = ε^{r m}`: the statements at `b̃ = ε^{r/τ}`, `τ` read the same number for every `τ`. -/
theorem rate_eq {ε : ℝ} (hε : 0 < ε) (r : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (m : ℝ) :
    (ε ^ (r / τ)) ^ (τ * m) = ε ^ (r * m) := by
  rw [← Real.rpow_mul hε.le]
  congr 1
  field_simp

/-! ## 2. The frame term against the core budget -/

/-- **R3, two-base form.** Weight exponent `u`, rate exponent `r`, loss exponent `lam`, prefactor `A`: if
`r + lam ≤ u` and `A ε^u ≤ 1`, then `A ε^{u(m+1)} ε^{-lam m} ≤ ε^{r m}` at every tag `m ≥ 0`. -/
theorem core_term_le {ε u r lam A m : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hexp : r + lam ≤ u)
    (hconst : A * ε ^ u ≤ 1) (hm : 0 ≤ m) :
    A * ε ^ (u * (m + 1)) * ε ^ (-(lam * m)) ≤ ε ^ (r * m) := by
  have e1 : ε ^ (u * (m + 1)) * ε ^ (-(lam * m)) = ε ^ u * ε ^ ((u - lam) * m) := by
    rw [← Real.rpow_add hε0, ← Real.rpow_add hε0]
    congr 1
    ring
  have h2 : ε ^ ((u - lam) * m) ≤ ε ^ (r * m) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1
      (by nlinarith [mul_nonneg (sub_nonneg.2 hexp) hm])
  calc A * ε ^ (u * (m + 1)) * ε ^ (-(lam * m)) = A * ε ^ u * ε ^ ((u - lam) * m) := by
        rw [mul_assoc, e1, mul_assoc]
    _ ≤ 1 * ε ^ (r * m) := mul_le_mul hconst h2 (Real.rpow_nonneg hε0.le _) zero_le_one
    _ = ε ^ (r * m) := one_mul _

/-- **R3 fails when the weight exponent is below `r + lam`.** For `0 < ε < 1`, `A > 0`, `u < r + lam`:
the frame term exceeds the core budget at every tag above `(log_ε A + u)/(r + lam − u)`. With one base for
weights and rate (`u = r`) this is the case as soon as `lam > 0`. -/
theorem core_term_gt {ε u r lam A : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hA : 0 < A)
    (hexp : u < r + lam) :
    ∃ M0 : ℝ, ∀ m : ℝ, M0 < m → ε ^ (r * m) < A * ε ^ (u * (m + 1)) * ε ^ (-(lam * m)) := by
  obtain ⟨a, hAe⟩ : ∃ a : ℝ, ε ^ a = A := ⟨Real.logb ε A, Real.rpow_logb hε0 hε1.ne hA⟩
  have hd : 0 < r + lam - u := by linarith
  refine ⟨(a + u) / (r + lam - u), fun m hm => ?_⟩
  have hm' : a + u < m * (r + lam - u) := (div_lt_iff₀ hd).1 hm
  have e : A * ε ^ (u * (m + 1)) * ε ^ (-(lam * m)) = ε ^ (a + u * (m + 1) + -(lam * m)) := by
    rw [← hAe, ← Real.rpow_add hε0, ← Real.rpow_add hε0]
  rw [e]
  exact Real.rpow_lt_rpow_of_exponent_gt hε0 hε1 (by nlinarith)

/-- **A frozen birth of tag `mb` below the row's tag `m`.** Its term alone exceeds the core budget `ε^{r m}`
as soon as `a + u (mb + 1) − lam mb < r m` (prefactor `ε^a`). At fixed constants this holds for every
`m > (a + u (mb + 1) − lam mb)/r`: the closure over frozen births needs a bound on `m/mb`. -/
theorem small_tag_gt {ε u r lam a mb m : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (h : a + u * (mb + 1) - lam * mb < r * m) :
    ε ^ (r * m) < ε ^ a * ε ^ (u * (mb + 1)) * ε ^ (-(lam * mb)) := by
  rw [← Real.rpow_add hε0, ← Real.rpow_add hε0]
  exact Real.rpow_lt_rpow_of_exponent_gt hε0 hε1 (by linarith)

/-! ## 3. The sums over the frozen births -/

/-- A geometric sum over a finite set of naturals `≥ m` is at most `x^m/(1 − x)`. -/
theorem geom_tail {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) (T : Finset ℕ)
    (hT : ∀ j ∈ T, m ≤ j) : ∑ j ∈ T, x ^ j ≤ x ^ m / (1 - x) := by
  have hsub : T ⊆ Finset.Ico m (max m (T.sup id + 1)) := by
    intro j hj
    rw [Finset.mem_Ico]
    refine ⟨hT j hj, ?_⟩
    have h1 : j ≤ T.sup id := Finset.le_sup (f := id) hj
    exact lt_of_lt_of_le (Nat.lt_succ_of_le h1) (le_max_right _ _)
  have h1 : ∑ j ∈ T, x ^ j ≤ ∑ j ∈ Finset.Ico m (max m (T.sup id + 1)), x ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hx0 _
  have h2 : ∑ j ∈ Finset.Ico m (max m (T.sup id + 1)), x ^ j =
      (x ^ max m (T.sup id + 1) - x ^ m) / (x - 1) := geom_sum_Ico hx1.ne (le_max_left _ _)
  have hd : 0 < 1 - x := by linarith
  have h3 : (x ^ max m (T.sup id + 1) - x ^ m) / (x - 1) ≤ x ^ m / (1 - x) := by
    rw [div_le_div_iff_of_pos_right' hd (x := x) (N := max m (T.sup id + 1)) (m := m)]
    exact pow_nonneg hx0 _
  linarith
where
  /-- `(x^N − x^m)/(x − 1) ≤ x^m/(1 − x) ↔ 0 ≤ x^N` for `x < 1`. -/
  div_le_div_iff_of_pos_right' {x : ℝ} {N m : ℕ} (hd : 0 < 1 - x) :
      ((x ^ N - x ^ m) / (x - 1) ≤ x ^ m / (1 - x)) = (0 ≤ x ^ N) := by
    have e : (x ^ N - x ^ m) / (x - 1) = (x ^ m - x ^ N) / (1 - x) := by
      rw [← neg_sub (x ^ m) (x ^ N), ← neg_sub 1 x, neg_div_neg_eq]
    rw [e, div_le_div_iff_of_pos_right hd]
    simp

/-- The terms of the frozen births of tags in `T ⊆ [m, ∞)`, at most `ν` per tag, sum to at most
`ν A ε^u x^m/(1 − x)`, `x = ε^{u − lam}`. -/
theorem sum_terms_le {ε u lam A : ℝ} {ν : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1) (hA : 0 ≤ A)
    (hlam : lam < u) (m : ℕ) (T : Finset ℕ) (hT : ∀ j ∈ T, m ≤ j) :
    ∑ j ∈ T, (ν : ℝ) * (A * ε ^ (u * ((j : ℝ) + 1)) * ε ^ (-(lam * (j : ℝ)))) ≤
      (ν : ℝ) * A * ε ^ u * ((ε ^ (u - lam)) ^ m / (1 - ε ^ (u - lam))) := by
  have hx0 : 0 < ε ^ (u - lam) := Real.rpow_pos_of_pos hε0 _
  have hx1 : ε ^ (u - lam) < 1 := Real.rpow_lt_one hε0.le hε1 (by linarith)
  have hterm : ∀ j : ℕ, (ν : ℝ) * (A * ε ^ (u * ((j : ℝ) + 1)) * ε ^ (-(lam * (j : ℝ)))) =
      (ν : ℝ) * A * ε ^ u * (ε ^ (u - lam)) ^ j := by
    intro j
    have h : ε ^ (u * ((j : ℝ) + 1)) * ε ^ (-(lam * (j : ℝ))) = ε ^ u * (ε ^ (u - lam)) ^ j := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le, ← Real.rpow_add hε0, ← Real.rpow_add hε0]
      congr 1
      ring
    rw [mul_assoc A, h]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (geom_tail hx0.le hx1 m T hT)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg ν) hA) (Real.rpow_nonneg hε0.le _))

/-- **The core closure over frozen births of tag at least the row's tag `m`**: if `r + lam ≤ u` and
`ν A ε^u ≤ 1 − ε^{u − lam}`, the sum of the frame terms is at most the core budget `ε^{r m}`. -/
theorem core_closure {ε u r lam A : ℝ} {ν : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1) (hA : 0 ≤ A)
    (hlam : lam < u) (hexp : r + lam ≤ u) (m : ℕ) (T : Finset ℕ) (hT : ∀ j ∈ T, m ≤ j)
    (hconst : (ν : ℝ) * A * ε ^ u ≤ 1 - ε ^ (u - lam)) :
    ∑ j ∈ T, (ν : ℝ) * (A * ε ^ (u * ((j : ℝ) + 1)) * ε ^ (-(lam * (j : ℝ)))) ≤
      ε ^ (r * (m : ℝ)) := by
  have hx0 : 0 < ε ^ (u - lam) := Real.rpow_pos_of_pos hε0 _
  have hx1 : ε ^ (u - lam) < 1 := Real.rpow_lt_one hε0.le hε1 (by linarith)
  have hd : 0 < 1 - ε ^ (u - lam) := by linarith
  have hq : 0 ≤ (ε ^ (u - lam)) ^ m / (1 - ε ^ (u - lam)) :=
    div_nonneg (pow_nonneg hx0.le _) hd.le
  calc ∑ j ∈ T, (ν : ℝ) * (A * ε ^ (u * ((j : ℝ) + 1)) * ε ^ (-(lam * (j : ℝ))))
      ≤ (ν : ℝ) * A * ε ^ u * ((ε ^ (u - lam)) ^ m / (1 - ε ^ (u - lam))) :=
        sum_terms_le hε0 hε1 hA hlam m T hT
    _ ≤ (1 - ε ^ (u - lam)) * ((ε ^ (u - lam)) ^ m / (1 - ε ^ (u - lam))) :=
        mul_le_mul_of_nonneg_right hconst hq
    _ = (ε ^ (u - lam)) ^ m := by field_simp
    _ = ε ^ ((u - lam) * (m : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
    _ ≤ ε ^ (r * (m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le
          (by nlinarith [mul_nonneg (sub_nonneg.2 hexp) (Nat.cast_nonneg (α := ℝ) m)])

/-- **The free closure** `Σ_b N_b ≤ 1/10` over frozen births of tag at least `m0` (the least tag). -/
theorem free_closure {ε u lam A : ℝ} {ν : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1) (hA : 0 ≤ A)
    (hlam : lam < u) (m0 : ℕ) (T : Finset ℕ) (hT : ∀ j ∈ T, m0 ≤ j)
    (hconst : (ν : ℝ) * A * ε ^ u * (ε ^ (u - lam)) ^ m0 ≤ (1 - ε ^ (u - lam)) / 10) :
    ∑ j ∈ T, (ν : ℝ) * (A * ε ^ (u * ((j : ℝ) + 1)) * ε ^ (-(lam * (j : ℝ)))) ≤ 1 / 10 := by
  have hx1 : ε ^ (u - lam) < 1 := Real.rpow_lt_one hε0.le hε1 (by linarith)
  have hd : 0 < 1 - ε ^ (u - lam) := by linarith
  refine (sum_terms_le hε0 hε1 hA hlam m0 T hT).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hd]
  linarith

/-! ## 4. The condition in the variables of `RunConstStmt` -/

/-- With ONE base `b̃ = ε^{β_B/2}` for the weights and the rate `b̃^τ`: `u = β_B/2 = (δ + κ)/τ`,
`r = δ + κ`. The R3 condition `r + (κ + θ) ≤ u` reads `τ (δ + 2κ + θ) ≤ δ + κ`. -/
theorem r3_iff {δ κ θ τ : ℝ} (hτ : 0 < τ) :
    (δ + κ) + (κ + θ) ≤ (δ + κ) / τ ↔ τ * (δ + 2 * κ + θ) ≤ δ + κ := by
  rw [le_div_iff₀ hτ]
  constructor <;> intro h <;> linarith

/-- At `τ = 1` the one-base condition fails for every `δ` as soon as `κ + θ > 0`
(`QUO2a.r3_condition_fails_Cs`, with the dimension exponent). -/
theorem r3_tau_one_fails {δ κ θ : ℝ} (h : 0 < κ + θ) : ¬ ((δ + κ) + (κ + θ) ≤ (δ + κ) / 1) := by
  rw [div_one]
  linarith

/-- `κ_B = κ/2 = 2.5·10⁻⁶` at `F3` (`QPConstEx.κBT`). -/
def kB : ℝ := 5 / 10 ^ 6 / 2

/-- **`qStar` unchanged (`δ = 1`), `τ = 1/2`**: `u = 2(1 + κ_B)`, slack `1 − θ` per unit tag. -/
theorem r3_half {θ : ℝ} (hθ : θ ≤ 1) : (1 + kB) + (kB + θ) ≤ (1 + kB) / (1 / 2) := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- **Weights on the base of `Cs` (`u = 1 + κ_B`), `δ = 1/2`**: slack `1/2 − κ_B − θ`. -/
theorem r3_delta_half {θ : ℝ} (hθ : θ ≤ 1 / 2 - kB) : (1 / 2 + kB) + (kB + θ) ≤ 1 + kB := by
  linarith

/-- With the weights on the base of `Cs` (`u = 1 + κ_B`) the condition is `δ ≤ 1 − κ_B − θ`. -/
theorem delta_max {δ θ : ℝ} : (δ + kB) + (kB + θ) ≤ 1 + kB ↔ δ ≤ 1 - kB - θ := by
  constructor <;> intro h <;> linarith

/-! ## 5. The dimension factor -/

/-- The dimension exponent `θ_N = 108 log 2 / log (1/ε)`. -/
def thetaN (ε : ℝ) : ℝ := 108 * Real.log 2 / Real.log (1 / ε)

/-- `2^{108 m} = ε^{-θ_N m}` (`|clip B| ≤ 216 m`, factor `2^{|clip B|/2}`). -/
theorem two_rpow_eq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (m : ℝ) :
    (2 : ℝ) ^ (108 * m) = ε ^ (-(thetaN ε * m)) := by
  have hne : Real.log ε ≠ 0 := (Real.log_neg hε0 hε1).ne
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hε0]
  congr 1
  unfold thetaN
  rw [one_div, Real.log_inv]
  field_simp

theorem thetaN_le {ε L0 : ℝ} (hL0 : 0 < L0) (h : L0 ≤ Real.log (1 / ε)) :
    thetaN ε ≤ 108 * Real.log 2 / L0 := by
  unfold thetaN
  exact div_le_div_of_nonneg_left (by positivity) hL0 h

/-- If `ε ≤ 2^{-K}` then `2^{108 m} ≤ ε^{-(108/K) m}`: `θ_N ≤ 108/K`. -/
theorem two_rpow_le {ε K : ℝ} (hε0 : 0 < ε) (hK : 0 < K) (h : ε ≤ (2 : ℝ) ^ (-K)) {m : ℝ}
    (hm : 0 ≤ m) : (2 : ℝ) ^ (108 * m) ≤ ε ^ (-(108 / K * m)) := by
  have hneg : -(108 / K * m) ≤ 0 := by
    have : 0 ≤ 108 / K * m := by positivity
    linarith
  have h1 : ((2 : ℝ) ^ (-K)) ^ (-(108 / K * m)) ≤ ε ^ (-(108 / K * m)) :=
    Real.rpow_le_rpow_of_nonpos hε0 h hneg
  have h2 : ((2 : ℝ) ^ (-K)) ^ (-(108 / K * m)) = (2 : ℝ) ^ (108 * m) := by
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
  rw [h2] at h1
  exact h1

/-! ## 6. The cut of DR -/

/-- Copy of `QPDRA.eDR` (`imbrie/QPDRARow.lean`): the cut for DR (10.3) at `a₀ = 1`, `η₀ = 1/5`. -/
def eDR (δ CQ : ℝ) : ℝ := min (Real.exp (-(1 / δ))) ((15 * CQ + 1)⁻¹ ^ (1 / δ))

/-- The cut decreases with `δ`: a smaller `δ` shrinks the range of the family. -/
theorem eDR_mono {δ δ' CQ : ℝ} (hδ' : 0 < δ') (h : δ' ≤ δ) (hC : 0 ≤ CQ) :
    eDR δ' CQ ≤ eDR δ CQ := by
  have hinv : 1 / δ ≤ 1 / δ' := one_div_le_one_div_of_le hδ' h
  have hb0 : 0 < (15 * CQ + 1)⁻¹ := inv_pos.mpr (by linarith)
  have hb1 : (15 * CQ + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact min_le_min (Real.exp_le_exp.mpr (by linarith))
    (Real.rpow_le_rpow_of_exponent_ge hb0 hb1 hinv)

theorem exp_neg_one_gt : (1 / 3 : ℝ) < Real.exp (-1) := by
  rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
  have := Real.exp_one_lt_d9
  norm_num at this ⊢
  linarith

/-- At `qStar`: `eDR 1 254873 = 1/3823096`. -/
theorem eDR_one : eDR 1 254873 = 1 / 3823096 := by
  unfold eDR
  have h1 : ((15 * (254873 : ℝ) + 1)⁻¹) ^ (1 / (1 : ℝ)) = 1 / 3823096 := by
    rw [div_one, Real.rpow_one]
    norm_num
  rw [h1, div_one]
  exact min_eq_right (by have := exp_neg_one_gt; linarith)

/-- At `δ = 1/2`: `eDR (1/2) 254873 = 1/3823096²`. -/
theorem eDR_half : eDR (1 / 2) 254873 = 1 / 3823096 ^ 2 := by
  unfold eDR
  have h1 : ((15 * (254873 : ℝ) + 1)⁻¹) ^ (1 / (1 / 2 : ℝ)) = 1 / 3823096 ^ 2 := by
    rw [show (1 / (1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h2 : (1 / 9 : ℝ) < Real.exp (-(1 / (1 / 2))) := by
    have e : Real.exp (-(1 / (1 / 2))) = Real.exp (-1) * Real.exp (-1) := by
      rw [← Real.exp_add]
      norm_num
    rw [e]
    have := exp_neg_one_gt
    nlinarith
  rw [h1]
  exact min_eq_right (by linarith [show (1 : ℝ) / 3823096 ^ 2 < 1 / 9 by norm_num])

/-! ## 7. The tag threshold for a frozen birth nested in a core of larger tag -/

/-- The run's own base: records of grade `p` have norm `≤ weight · Γ^p`, `Γ = ε^{B−1} = ε^{161}` at `F3`. The
first grade above a first-clock birth (tag `a_1 = 40`) is `41`; a core of tag `a_10 = 7873` has core budget
`ε^{(1 + κ_B)·7873}` at `qStar`. **The budget is below `Γ^{41}`**: `161·41 = 6601 < (1 + κ_B)·7873`. -/
theorem budget_lt_first_grade {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ε ^ ((1 + kB) * 7873) < ε ^ ((161 : ℝ) * (40 + 1)) :=
  Real.rpow_lt_rpow_of_exponent_gt hε0 hε1 (by unfold kB; norm_num)

/-- One clock earlier (`a_9 = 4374`) the budget is still above `Γ^{41}`: `(1 + κ_B)·4374 < 6601`. -/
theorem budget_gt_first_grade {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ε ^ ((161 : ℝ) * (40 + 1)) < ε ^ ((1 + kB) * 4374) :=
  Real.rpow_lt_rpow_of_exponent_gt hε0 hε1 (by unfold kB; norm_num)

/-- At `δ = 1/2` the threshold moves by two clocks (`a_11 = 14171`): `6601 < (1/2 + κ_B)·14171`. -/
theorem budget_lt_first_grade_half {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ε ^ ((1 / 2 + kB) * 14171) < ε ^ ((161 : ℝ) * (40 + 1)) :=
  Real.rpow_lt_rpow_of_exponent_gt hε0 hε1 (by unfold kB; norm_num)

end QCBudArith
