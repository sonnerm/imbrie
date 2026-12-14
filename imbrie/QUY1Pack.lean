import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # QUY1Pack · CP2-B (2.2)–(2.3): the packing `Σ_𝒫 M_P ≤ C_G n`, `#𝒫 ≤ C_G n/a₀`

Round QA, work against upstream (2026-12-07), target `QUY1`. Log: `imbrie/QU_Y1_log.md`.

**Source.** CP2-B §2: "Take the youngest, largest-tag owner core of each processed cell. These cores
are distinct, retain minimum-tag separation, and have tags in `[a_0, n/q_-]`. For cores with
representative points in an interval of length `R′`, separation implies `N(t) − 1 ≤ R′/(A t^{p_geo})`
for the number `N(t)` with tag at least `t`. Remove a largest tag and integrate this counting
function. Since tags are at least one, `Σ_{i≠max} m_i ≤ (R′/A)(1 + ∫_1^∞ t^{−p_geo} dt) = C_lc R′/A`
(2.2) … `Σ_{P∈𝒫} M_P ≤ C_G n`, `#𝒫 ≤ C_G n/a_0`, `C_G = 1/q_- + (C_lc/A)(C_phys + 2G/q_- + 2H_c)`
(2.3)."

**Proved here** (pure counting; the register facts are the hypotheses):
* `layer_cake`: `Σ_P M_P = Σ_{t=1}^{M_max} N(t)` (tags `≤ M_max`);
* `psum_le`: `Σ_{t=1}^{M} t^{−p} ≤ p/(p − 1)` for `p > 1` (`C_lc`; the integral comparison
  `AntitoneOn.sum_le_integral` and `integral_rpow`);
* `pack_sum`: from `N(t) ≤ 1 + c t^{−p}` for every integer `t ≥ 1`: `Σ_P M_P ≤ M_max + c·p/(p−1)`.

The paper's sum `Σ_{i≠max} m_i ≤ C_lc R′/A` plus the largest tag `≤ n/q₋` is the same bound: here
the `1` of `N(t) ≤ 1 + …` is summed over `t ≤ M_max`.

**Not proved here (register geometry):** the owner map (one core per
processed cell, distinct, tag `∈ [a₀, n/q₋]`), the separation count `N(t) ≤ 1 + R′/(A t^{p_geo})`
(the register's minimum-tag separation), and the length `R′ ≤ (C_phys + 2G/q₋ + 2H_c) n` (CP2-B
(2.1), CP's unfolding estimate). -/

set_option autoImplicit false

noncomputable section
open Finset

namespace QUY1Pack

/-- **Layer cake**: `Σ_P M_P = Σ_{t=1}^{M_max} #{P : t ≤ M_P}` when every tag is `≤ M_max`. -/
theorem layer_cake (Pc : Finset ℕ) (M : ℕ → ℕ) (Mmax : ℕ) (hmax : ∀ P ∈ Pc, M P ≤ Mmax) :
    ∑ P ∈ Pc, M P = ∑ t ∈ Icc 1 Mmax, (Pc.filter fun P => t ≤ M P).card := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun P t => t ≤ M P)
    (s := Pc) (t := Icc 1 Mmax)
  simp only [bipartiteAbove, bipartiteBelow] at h
  rw [← h]
  refine sum_congr rfl fun P hP => ?_
  have e : (Icc 1 Mmax).filter (fun t => t ≤ M P) = Icc 1 (M P) := by
    ext t
    simp only [mem_filter, mem_Icc]
    have := hmax P hP
    omega
  rw [e, Nat.card_Icc]
  omega

/-- The tail of the `p`-series: `Σ_{i<a} (2 + i)^{−p} ≤ 1/(p − 1)`. -/
theorem psum_tail_le {p : ℝ} (hp : 1 < p) (a : ℕ) :
    ∑ i ∈ range a, ((1 : ℝ) + ↑(i + 1)) ^ (-p) ≤ 1 / (p - 1) := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-p)) (Set.Icc 1 (1 + (a : ℝ))) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le one_pos hx.1) hxy (by linarith)
  have h1 := AntitoneOn.sum_le_integral (f := fun x : ℝ => x ^ (-p)) (x₀ := 1) (a := a) hanti
  have h0 : (0 : ℝ) ∉ Set.uIcc 1 (1 + (a : ℝ)) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro h
    linarith [h.1]
  have h2 := integral_rpow (a := 1) (b := 1 + (a : ℝ)) (r := -p) (Or.inr ⟨by linarith, h0⟩)
  rw [h2, Real.one_rpow] at h1
  have hpos : 0 < (1 + (a : ℝ)) ^ (-p + 1) := Real.rpow_pos_of_pos (by linarith) _
  have e : ((1 + (a : ℝ)) ^ (-p + 1) - 1) / (-p + 1) = (1 - (1 + (a : ℝ)) ^ (-p + 1)) / (p - 1) := by
    rw [show -p + 1 = -(p - 1) by ring, div_neg, ← neg_div, neg_sub]
  rw [e] at h1
  refine h1.trans ?_
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- **`C_lc`**: `Σ_{t=1}^{M} t^{−p} ≤ p/(p − 1)` for `p > 1`. -/
theorem psum_le {p : ℝ} (hp : 1 < p) (M : ℕ) :
    ∑ t ∈ Icc 1 M, ((t : ℝ) ^ (-p)) ≤ p / (p - 1) := by
  have hp1 : 0 < p - 1 := by linarith
  have e : Icc 1 M = (range M).map ⟨fun i => i + 1, add_left_injective 1⟩ := by
    ext t
    simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro h; exact ⟨t - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [e, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rcases M with _ | a
  · simp only [range_zero, sum_empty]
    positivity
  · rw [sum_range_succ']
    have ht := psum_tail_le hp a
    have e2 : ∑ i ∈ range a, ((((i + 1 + 1 : ℕ)) : ℝ) ^ (-p)) =
        ∑ i ∈ range a, ((1 : ℝ) + ↑(i + 1)) ^ (-p) := by
      refine sum_congr rfl fun i _ => ?_
      push_cast
      ring_nf
    rw [e2]
    have e3 : (((0 + 1 : ℕ) : ℝ)) ^ (-p) = 1 := by simp
    rw [e3]
    have : p / (p - 1) = 1 / (p - 1) + 1 := by field_simp; ring
    rw [this]
    linarith

/-- **CP2-B (2.2), the counting form**: tags `≤ M_max` with `N(t) ≤ 1 + c t^{−p}` at every integer
`t ≥ 1` give `Σ_P M_P ≤ M_max + c · p/(p − 1)`. -/
theorem pack_sum (Pc : Finset ℕ) (M : ℕ → ℕ) (Mmax : ℕ) {p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c)
    (hmax : ∀ P ∈ Pc, M P ≤ Mmax)
    (hsep : ∀ t : ℕ, 1 ≤ t → ((Pc.filter fun P => t ≤ M P).card : ℝ) ≤ 1 + c * (t : ℝ) ^ (-p)) :
    ((∑ P ∈ Pc, M P : ℕ) : ℝ) ≤ Mmax + c * (p / (p - 1)) := by
  rw [layer_cake Pc M Mmax hmax, Nat.cast_sum]
  have h1 : ∑ t ∈ Icc 1 Mmax, (((Pc.filter fun P => t ≤ M P).card : ℕ) : ℝ) ≤
      ∑ t ∈ Icc 1 Mmax, (1 + c * (t : ℝ) ^ (-p)) :=
    sum_le_sum fun t ht => hsep t (mem_Icc.1 ht).1
  rw [sum_add_distrib, ← mul_sum] at h1
  have h2 : ∑ _t ∈ Icc 1 Mmax, (1 : ℝ) = Mmax := by
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    congr 1
  rw [h2] at h1
  have h3 : c * ∑ t ∈ Icc 1 Mmax, (t : ℝ) ^ (-p) ≤ c * (p / (p - 1)) :=
    mul_le_mul_of_nonneg_left (psum_le hp Mmax) hc
  linarith

end QUY1Pack
