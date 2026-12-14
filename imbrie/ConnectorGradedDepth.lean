import imbrie.ConnectorGradedAmplitude

/-! # Amplitudes from floors with one floor base per rotation: the arithmetic

Companion of `imbrie/t1_depth_check.md` (check of `fables_opinion.md` §99.3).

`Amplitude.det_bound` and `Amplitude.amplitude_of_floors` already take one
floor base `η j` per rotation. Here the bases are `η j = exp (-(t · x j))`
(that is `|γ|^(x j)` for `|γ| = exp (-t)`), and the rate is computed.

* `rate_exp_eq`: `rate k = A^(∑_{j<k} 1/cut j) · |γ| · exp (3 t ∑_{j<k} x j)`.
* `rate_exp_le`: `rate k ≤ A^(15/7) · |γ| · exp (3 t s)` if `∑_{j<k} x j ≤ s`.
* `sum_x_le`: for `x j = c / cut j + lam`, `∑_{j<k} x j ≤ (15/7) c + k · lam`.
* `rate_depth`: for `|γ| = exp (-t)` and that choice of `x`,
  `rate (k+1) ≤ A^(15/7) · exp (-(t (1 - 3 ((15/7) c + (k+1) lam))))`.
* `amplitude_at_depth`: hence, with the floors of the rotations `j ≤ k` at
  the bases `η j`, the amplitude test of rotation `k` with threshold `ε^α`
  holds as soon as
  `32^(15/7) · exp (-(t (1 - 3 ((15/7) c + (k+1) lam)))) ≤ ε^α`.

The sum runs over `j ≤ k`: the floor of rotation `k` itself is spent in the
shell of rotation `k`. Nothing here is probabilistic, and nothing here shows
that the floor hypothesis is satisfiable (no witness is given).
-/

noncomputable section
open Finset
namespace ImbrieModel.GraphRotation.ConnectorGraded.Depth
open Amplitude

/-- The floor base of rotation `j`: `exp (-(t · x j))`. -/
def eta (t : ℝ) (x : ℕ → ℝ) (j : ℕ) : ℝ := Real.exp (-(t * x j))

theorem profile_exp {A t : ℝ} (hA : 32 ≤ A) (ht : 0 ≤ t) {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) :
    Profile (shellConst A) (eta t x) :=
  ⟨shellConst_one (by linarith), fun j => hA.trans (shellConst_pow (by linarith) j).ge,
    fun _ => Real.exp_pos _, fun j => Real.exp_le_one_iff.mpr (by
      have := mul_nonneg ht (hx j)
      linarith)⟩

/-- The rate in closed form. -/
theorem rate_exp_eq {A : ℝ} (hA : 0 < A) (t : ℝ) (x : ℕ → ℝ) (γ : ℝ) (k : ℕ) :
    rate (shellConst A) (eta t x) γ k =
      A ^ (∑ j ∈ range k, (1 : ℝ) / cut j) * |γ| *
        Real.exp (3 * t * ∑ j ∈ range k, x j) := by
  induction k with
  | zero => simp [rate]
  | succ k ih =>
    change shellConst A k * rate (shellConst A) (eta t x) γ k / eta t x k ^ 3 = _
    have e : (eta t x k ^ 3)⁻¹ = Real.exp (3 * t * x k) := by
      unfold eta
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      push_cast
      ring
    rw [ih, sum_range_succ, sum_range_succ, Real.rpow_add hA, div_eq_mul_inv, e, mul_add,
      Real.exp_add]
    unfold shellConst
    ring

theorem rate_exp_le {A t : ℝ} (hA : 1 ≤ A) (ht : 0 ≤ t) (x : ℕ → ℝ) (γ : ℝ) (k : ℕ)
    {s : ℝ} (hs : ∑ j ∈ range k, x j ≤ s) :
    rate (shellConst A) (eta t x) γ k ≤ A ^ (15/7 : ℝ) * |γ| * Real.exp (3 * t * s) := by
  rw [rate_exp_eq (by linarith)]
  have h1 : A ^ (∑ j ∈ range k, (1 : ℝ) / cut j) ≤ A ^ (15/7 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hA (sum_inv_cut_le k)
  have h2 : Real.exp (3 * t * ∑ j ∈ range k, x j) ≤ Real.exp (3 * t * s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (by linarith))
  have a0 : 0 ≤ A ^ (15/7 : ℝ) := Real.rpow_nonneg (by linarith) _
  exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg γ)) h2 (Real.exp_pos _).le
    (mul_nonneg a0 (abs_nonneg γ))

/-- The exponents `x j = c / cut j + lam`: the part `c / cut j` is summable. -/
theorem sum_x_le {c : ℝ} (hc : 0 ≤ c) (lam : ℝ) (k : ℕ) :
    ∑ j ∈ range k, (c / cut j + lam) ≤ 15/7 * c + k * lam := by
  have e : ∑ j ∈ range k, (c / cut j + lam) =
      c * ∑ j ∈ range k, (1 : ℝ) / cut j + k * lam := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  rw [e]
  have := mul_le_mul_of_nonneg_left (sum_inv_cut_le k) hc
  linarith

/-- **The rate at depth `k+1`** for `|γ| = exp (-t)` and
`x j = c / cut j + lam`. -/
theorem rate_depth {A t c lam γ : ℝ} (hA : 1 ≤ A) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hγ : |γ| = Real.exp (-t)) (k : ℕ) :
    rate (shellConst A) (eta t fun j => c / cut j + lam) γ (k+1) ≤
      A ^ (15/7 : ℝ) *
        Real.exp (-(t * (1 - 3 * (15/7 * c + ((k : ℝ) + 1) * lam)))) := by
  have s := sum_x_le hc lam (k+1)
  push_cast at s
  refine (rate_exp_le hA ht _ γ (k+1) s).trans (le_of_eq ?_)
  rw [hγ, mul_assoc, ← Real.exp_add]
  congr 2
  ring

section Run
variable (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- **Amplitudes from floors with one base per rotation.** With the floors
of the rotations `j ≤ k` at the bases `exp (-(t (c / cut j + lam)))`, and
`|γ| = exp (-t)`, the amplitude test of rotation `k` with threshold `ε^α`
holds if `32^(15/7) exp (-(t (1 - 3 ((15/7) c + (k+1) lam)))) ≤ ε^α`. -/
theorem amplitude_at_depth {t c lam ε α : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) (hl : 0 ≤ lam)
    (hγ : |γ| = Real.exp (-t)) (hω : ∀ z, |transverse ω z| ≤ 1) (he : 0 ≤ ε) (k : ℕ)
    (fl : cfloors γ ω o L N (eta t fun j => c / cut j + lam) (k+1))
    (small : (32 : ℝ) ^ (15/7 : ℝ) *
      Real.exp (-(t * (1 - 3 * (15/7 * c + ((k : ℝ) + 1) * lam)))) ≤ ε ^ α) :
    CAmp ε α (cfamily L N k) (cut (k+1)) (csnapshot γ ω o L N k) :=
  amplitude_of_floors γ ω o L N
    (profile_exp le_rfl ht fun j => add_nonneg (div_nonneg hc (Nat.cast_nonneg _)) hl)
    hω he k fl ((rate_depth (by norm_num) ht hc hγ k).trans small)

end Run

end ImbrieModel.GraphRotation.ConnectorGraded.Depth
