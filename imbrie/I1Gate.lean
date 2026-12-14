import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# I1Gate: the gate of a birth reads the gaps (BR 04, re-proved as (G) in `i1_structure.md` 4.3)

`f_p(x) = 1/(1 + x^{2p})`. For blocks `K^{(y)}` (`y` ranging over `M` control labels) of dimension
`d` with eigenvalues `λ^y`, `𝖲 = Σ_y Σ_{a ≠ a'} f_p((λ^y_a − λ^y_{a'})/g)`; this is
`Σ_y [Tr_HS f_p(ad K^{(y)}/g) − d]` (the diagonal terms are `f_p(0) = 1`).
`χ = ϑ(𝖲)` with `ϑ = 1` on `(−∞, 1/4]` and `ϑ = 0` on `[1/2, ∞)`.

(G): if some gap is `≤ g` then `𝖲 ≥ 1` and `χ = 0`; with `p = p_B = max{1, ⌈log(4Md(d−1))/(2 log 2)⌉}`,
if every gap is `≥ 2g` then `𝖲 ≤ 1/4` and `χ = 1`. Hence `χ > 0` forces every gap to exceed `g`.
-/

namespace I1Gate

/-- `f_p(x) = 1 / (1 + x^{2p})`. -/
noncomputable def fp (p : ℕ) (x : ℝ) : ℝ := 1 / (1 + x ^ (2 * p))

theorem pow_two_mul_nonneg (p : ℕ) (x : ℝ) : 0 ≤ x ^ (2 * p) :=
  (even_two_mul p).pow_nonneg x

theorem den_pos (p : ℕ) (x : ℝ) : 0 < 1 + x ^ (2 * p) := by
  have := pow_two_mul_nonneg p x
  linarith

theorem fp_pos (p : ℕ) (x : ℝ) : 0 < fp p x :=
  one_div_pos.2 (den_pos p x)

theorem fp_nonneg (p : ℕ) (x : ℝ) : 0 ≤ fp p x := (fp_pos p x).le

/-- `|x| ≤ 1` gives `f_p(x) ≥ 1/2` (every `p`, also `p = 0`, where `f_0 = 1/2`). -/
theorem half_le_fp (p : ℕ) {x : ℝ} (hx : |x| ≤ 1) : 1 / 2 ≤ fp p x := by
  have h1 : x ^ (2 * p) ≤ 1 := by
    rw [← pow_abs_two_mul]
    exact pow_le_one₀ (abs_nonneg x) hx
  exact one_div_le_one_div_of_le (den_pos p x) (by linarith)

/-- `|x| ≥ 2` gives `f_p(x) ≤ 4^{-p}`. -/
theorem fp_le_of_two_le (p : ℕ) {x : ℝ} (hx : 2 ≤ |x|) : fp p x ≤ 1 / 4 ^ p := by
  have h1 : (4 : ℝ) ^ p ≤ x ^ (2 * p) := by
    rw [← pow_abs_two_mul, pow_mul]
    refine pow_le_pow_left₀ (by norm_num) ?_ p
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ |x| ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]

/-- `𝖲 = Σ_y Σ_{a ≠ a'} f_p((λ^y_a − λ^y_{a'})/g)`. -/
noncomputable def gateSum (p : ℕ) (g : ℝ) (lam : ι → d → ℝ) : ℝ :=
  ∑ y, ∑ a, ∑ a' ∈ Finset.univ.erase a, fp p ((lam y a - lam y a') / g)

/-- A gap `≤ g` in some block gives `𝖲 ≥ 1` (the two terms of the pair are each `≥ 1/2`). -/
theorem one_le_gateSum (p : ℕ) {g : ℝ} (hg : 0 < g) (lam : ι → d → ℝ) {y : ι} {a a' : d}
    (haa : a ≠ a') (h : |lam y a - lam y a'| ≤ g) : 1 ≤ gateSum p g lam := by
  have hF : ∀ y a a', 0 ≤ fp p ((lam y a - lam y a') / g) := fun _ _ _ => fp_nonneg _ _
  have hin : ∀ y a, 0 ≤ ∑ b ∈ Finset.univ.erase a, fp p ((lam y a - lam y b) / g) :=
    fun y a => Finset.sum_nonneg fun b _ => hF y a b
  have h1 : (1 : ℝ) / 2 ≤ fp p ((lam y a - lam y a') / g) := by
    apply half_le_fp
    rw [abs_div, abs_of_pos hg, div_le_one hg]
    exact h
  have h2 : (1 : ℝ) / 2 ≤ fp p ((lam y a' - lam y a) / g) := by
    apply half_le_fp
    rw [abs_div, abs_of_pos hg, div_le_one hg, abs_sub_comm]
    exact h
  have h3 : fp p ((lam y a - lam y a') / g) ≤
      ∑ b ∈ Finset.univ.erase a, fp p ((lam y a - lam y b) / g) :=
    Finset.single_le_sum (f := fun b => fp p ((lam y a - lam y b) / g)) (fun b _ => hF y a b)
      (Finset.mem_erase.2 ⟨haa.symm, Finset.mem_univ _⟩)
  have h4 : fp p ((lam y a' - lam y a) / g) ≤
      ∑ b ∈ Finset.univ.erase a', fp p ((lam y a' - lam y b) / g) :=
    Finset.single_le_sum (f := fun b => fp p ((lam y a' - lam y b) / g)) (fun b _ => hF y a' b)
      (Finset.mem_erase.2 ⟨haa, Finset.mem_univ _⟩)
  have h5 : (∑ b ∈ Finset.univ.erase a, fp p ((lam y a - lam y b) / g)) +
      ∑ b ∈ Finset.univ.erase a', fp p ((lam y a' - lam y b) / g) ≤
      ∑ c, ∑ b ∈ Finset.univ.erase c, fp p ((lam y c - lam y b) / g) := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun c => ∑ b ∈ Finset.univ.erase c, fp p ((lam y c - lam y b) / g))
      (Finset.subset_univ {a, a'}) (fun c _ _ => hin y c)
    rwa [Finset.sum_pair haa] at h
  have h6 : ∑ c, ∑ b ∈ Finset.univ.erase c, fp p ((lam y c - lam y b) / g) ≤ gateSum p g lam :=
    Finset.single_le_sum
      (f := fun y => ∑ c, ∑ b ∈ Finset.univ.erase c, fp p ((lam y c - lam y b) / g))
      (fun y _ => Finset.sum_nonneg fun c _ => hin y c) (Finset.mem_univ y)
  linarith

/-- All gaps `≥ 2g`: each of the `M d (d−1)` terms is `≤ 4^{−p}`. -/
theorem gateSum_le (p : ℕ) {g : ℝ} (hg : 0 < g) (lam : ι → d → ℝ)
    (h : ∀ y a a', a ≠ a' → 2 * g ≤ |lam y a - lam y a'|) :
    gateSum p g lam ≤ ((Fintype.card ι * (Fintype.card d * (Fintype.card d - 1)) : ℕ) : ℝ) / 4 ^ p := by
  have hterm : ∀ y a, ∀ a' ∈ Finset.univ.erase a,
      fp p ((lam y a - lam y a') / g) ≤ 1 / 4 ^ p := by
    intro y a a' ha'
    apply fp_le_of_two_le
    rw [abs_div, abs_of_pos hg, le_div_iff₀ hg]
    exact h y a a' (Finset.ne_of_mem_erase ha').symm
  calc gateSum p g lam
      ≤ ∑ _y : ι, ∑ a : d, ∑ _a' ∈ Finset.univ.erase a, (1 / 4 ^ p : ℝ) :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun a _ =>
          Finset.sum_le_sum fun a' ha' => hterm y a a' ha'
    _ = ((Fintype.card ι * (Fintype.card d * (Fintype.card d - 1)) : ℕ) : ℝ) / 4 ^ p := by
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
        ring

/-- `p_B = max{1, ⌈log(4 M d (d−1)) / (2 log 2)⌉}`. -/
noncomputable def pB (M d : ℕ) : ℕ :=
  max 1 ⌈Real.log ((4 * (M * (d * (d - 1))) : ℕ) : ℝ) / (2 * Real.log 2)⌉₊

/-- `N ≤ 4^p` for `p = max{1, ⌈log N / (2 log 2)⌉}` (also for `N = 0`). -/
theorem le_four_pow_ceil (N : ℕ) :
    (N : ℝ) ≤ 4 ^ (max 1 ⌈Real.log (N : ℝ) / (2 * Real.log 2)⌉₊) := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · calc (N : ℝ) = 0 := by rw [h0, Nat.cast_zero]
      _ ≤ _ := by positivity
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hpos
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : Real.log (N : ℝ) / (2 * Real.log 2) ≤
        ((max 1 ⌈Real.log (N : ℝ) / (2 * Real.log 2)⌉₊ : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ (by positivity)] at h1
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h2 : Real.log (N : ℝ) ≤
        Real.log ((4 : ℝ) ^ (max 1 ⌈Real.log (N : ℝ) / (2 * Real.log 2)⌉₊)) := by
      rw [Real.log_pow, h4]
      exact h1
    exact (Real.log_le_log_iff hNpos (by positivity)).1 h2

theorem four_mul_le_pow_pB (M d : ℕ) : ((4 * (M * (d * (d - 1))) : ℕ) : ℝ) ≤ 4 ^ pB M d := by
  exact le_four_pow_ceil _

theorem gateSum_le_quarter {g : ℝ} (hg : 0 < g) (lam : ι → d → ℝ)
    (h : ∀ y a a', a ≠ a' → 2 * g ≤ |lam y a - lam y a'|) :
    gateSum (pB (Fintype.card ι) (Fintype.card d)) g lam ≤ 1 / 4 := by
  have h1 := gateSum_le (pB (Fintype.card ι) (Fintype.card d)) hg lam h
  have h2 : (4 : ℝ) * ((Fintype.card ι * (Fintype.card d * (Fintype.card d - 1)) : ℕ) : ℝ) ≤
      4 ^ pB (Fintype.card ι) (Fintype.card d) := by
    exact_mod_cast four_mul_le_pow_pB (Fintype.card ι) (Fintype.card d)
  have h4 : (0 : ℝ) < 4 ^ pB (Fintype.card ι) (Fintype.card d) := by positivity
  refine h1.trans ?_
  rw [div_le_iff₀ h4]
  linarith

/-- **(G).** `χ = ϑ(𝖲) > 0` forces every gap of every block to exceed `g`, for any `p` and any
`ϑ` vanishing on `[1/2, ∞)`. -/
theorem gap_of_gate_pos (p : ℕ) {g : ℝ} (hg : 0 < g) (lam : ι → d → ℝ) (ϑ : ℝ → ℝ)
    (hϑ : ∀ s, 1 / 2 ≤ s → ϑ s = 0) (hχ : 0 < ϑ (gateSum p g lam)) :
    ∀ y a a', a ≠ a' → g < |lam y a - lam y a'| := by
  intro y a a' haa
  by_contra hcon
  rw [not_lt] at hcon
  have h1 := one_le_gateSum p hg lam haa hcon
  rw [hϑ (gateSum p g lam) (by linarith)] at hχ
  exact lt_irrefl _ hχ

/-- The gate is open (`χ = 1`) when every gap is at least `2g` and `p = p_B`. -/
theorem gate_eq_one {g : ℝ} (hg : 0 < g) (lam : ι → d → ℝ) (ϑ : ℝ → ℝ)
    (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1)
    (h : ∀ y a a', a ≠ a' → 2 * g ≤ |lam y a - lam y a'|) :
    ϑ (gateSum (pB (Fintype.card ι) (Fintype.card d)) g lam) = 1 := by
  exact hϑ _ (gateSum_le_quarter hg lam h)

/-! ### One block (`M = 1`), two levels (`d = 2`) -/

theorem gateSum_one_two (p : ℕ) (g : ℝ) (lam : Fin 1 → Fin 2 → ℝ) :
    gateSum p g lam = fp p ((lam 0 0 - lam 0 1) / g) + fp p ((lam 0 1 - lam 0 0) / g) := by
  simp [gateSum, Fin.sum_univ_two]
  ring

end I1Gate
