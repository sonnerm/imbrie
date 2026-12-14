import imbrie.QPConstExGeom

/-! # QUGCbBudget · the count of the inertness route: a chain of reads is shorter than the collar

Round of 2026-12-07 19:00, row `QUGCb` (ring births, the inertness route). Log: `imbrie/QU_GCB_log.md`.

**The count** (log §1, §2.3). A ring birth acts in the step from PX clock `j' + 1` to `j' + 2`. A weak
pass at PX clock `k` carries the dependence on its frame by fewer than `s·a_k` cells of the current
partition (one width of a positive atom read through the reference energies or the plus labels: grade
`< a_k` by (J4), at most `s·p` cells by (J3)); births carry nothing; the final read of the row's state
(PX clock `K`) adds fewer than `s·a_K` cells. The ring cell lies at least `12 a_K + 1` cells away from the
principal's booking (it is outside `ctxG`). This file proves the arithmetic:

* `sum_le_of_ratio`: `7 Σ_{k=m}^{K} a_k ≤ 17 a_K` for every schedule with `17 a_n ≤ 10 a_{n+1}`;
* **`chain_lt_collar_aT`** (`F3`, `s = 3`, `a = aT`): `3 Σ_{k=m}^{K} a_k < 12 a_K + 1`, and the sharper
  `chain_le_aT`: `7 · 3 Σ_{k=m}^{K} a_k ≤ 51 a_K` (the reach is at most `(51/7) a_K ≈ 7.3 a_K`);
* `sum_le_of_qm`, **`chain_le_collar`** (any register parameters with `q₋ ≥ 4/3`):
  `3 Σ_{k=m}^{K} a_k ≤ 12 a_K` (the general condition of the route: `s · q₋ / (q₋ − 1) ≤ 12`);
* `radius_le`: the radius recursion `R_{k+1} ≤ R_k + w_k` from `R_{k₀} = 0` gives `R_K ≤ Σ_{k₀ ≤ k < K} w_k`;
  **`chain_short_F3`**: with per-pass widths `w_k ≤ 3 a_k` and a final width `≤ 3 a_K`, the total reach
  after the passes `j'+2, …, K−1` is `< 12 a_K + 1`.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators
open Finset

namespace QUGCbBudget

/-! ## Geometric sums of a schedule -/

/-- **A schedule with ratio `≥ 17/10` has geometric partial sums**: `7 Σ_{k=m}^{K} a_k ≤ 17 a_K`. -/
theorem sum_le_of_ratio (a : ℕ → ℕ) (h : ∀ n, 17 * a n ≤ 10 * a (n + 1)) (m : ℕ) :
    ∀ K, 7 * ∑ k ∈ Ico m (K + 1), a k ≤ 17 * a K := by
  intro K
  induction K with
  | zero =>
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp only [zero_add, Nat.Ico_succ_singleton, Finset.sum_singleton]
      omega
    · rw [Finset.Ico_eq_empty (by omega)]
      simp
  | succ K ih =>
    by_cases hmK : m ≤ K + 1
    · rw [Finset.sum_Ico_succ_top hmK]
      have h1 := h K
      by_cases hmK' : m ≤ K
      · have e : 7 * (∑ k ∈ Ico m (K + 1), a k + a (K + 1)) =
            7 * ∑ k ∈ Ico m (K + 1), a k + 7 * a (K + 1) := Nat.mul_add _ _ _
        rw [e]
        omega
      · have e0 : Ico m (K + 1) = ∅ := Finset.Ico_eq_empty (by omega)
        rw [e0, Finset.sum_empty, zero_add]
        omega
    · rw [Finset.Ico_eq_empty (by omega)]
      simp

/-- `7 Σ_{k=m}^{K} aT k ≤ 17 aT K` (`aT_ratio_nat`). -/
theorem sum_aT (m K : ℕ) :
    7 * ∑ k ∈ Ico m (K + 1), QPConstEx.aT k ≤ 17 * QPConstEx.aT K :=
  sum_le_of_ratio _ (fun n => (QPConstEx.aT_ratio_nat n).1) m K

/-- **The reach of a chain at `F3`**: `7 · (3 Σ_{k=m}^{K} a_k) ≤ 51 a_K`. -/
theorem chain_le_aT (m K : ℕ) :
    7 * (3 * ∑ k ∈ Ico m (K + 1), QPConstEx.aT k) ≤ 51 * QPConstEx.aT K := by
  have := sum_aT m K
  omega

/-- **A chain is shorter than the collar at `F3`**: `3 Σ_{k=m}^{K} a_k < 12 a_K + 1`. -/
theorem chain_lt_collar_aT (m K : ℕ) :
    3 * ∑ k ∈ Ico m (K + 1), QPConstEx.aT k < 12 * QPConstEx.aT K + 1 := by
  have := sum_aT m K
  omega

/-! ## Any register parameters with `q₋ ≥ 4/3` -/

/-- `(q₋ − 1) Σ_{k=m}^{K} a_k ≤ q₋ a_K` (from `lo_ratio`). -/
theorem sum_le_of_qm (par : PP.RegParams) (m : ℕ) :
    ∀ K, (par.qm - 1) * ∑ k ∈ Ico m (K + 1), (par.a k : ℝ) ≤ par.qm * par.a K := by
  have hq := par.qm_gt
  intro K
  induction K with
  | zero =>
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp only [zero_add, Nat.Ico_succ_singleton, Finset.sum_singleton]
      have ha0 : (0 : ℝ) ≤ par.a 0 := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_right (by linarith) ha0
    · rw [Finset.Ico_eq_empty (by omega)]
      simp only [Finset.sum_empty, mul_zero]
      exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
  | succ K ih =>
    have hr := par.lo_ratio K
    have ha : (0 : ℝ) ≤ par.a (K + 1) := Nat.cast_nonneg _
    by_cases hmK : m ≤ K + 1
    · rw [Finset.sum_Ico_succ_top hmK, mul_add]
      by_cases hmK' : m ≤ K
      · linarith
      · have e0 : Ico m (K + 1) = ∅ := Finset.Ico_eq_empty (by omega)
        rw [e0, Finset.sum_empty, mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_right (by linarith) ha
    · rw [Finset.Ico_eq_empty (by omega)]
      simp only [Finset.sum_empty, mul_zero]
      exact mul_nonneg (by linarith) ha

/-- **The general condition of the route**: if `q₋ ≥ 4/3`, then `3 Σ_{k=m}^{K} a_k ≤ 12 a_K`. -/
theorem chain_le_collar (par : PP.RegParams) (hq : (4 : ℝ) / 3 ≤ par.qm) (m K : ℕ) :
    3 * ∑ k ∈ Ico m (K + 1), (par.a k : ℝ) ≤ 12 * par.a K := by
  have h := sum_le_of_qm par m K
  have hq1 : 0 < par.qm - 1 := by linarith [par.qm_gt]
  have ha : (0 : ℝ) ≤ par.a K := Nat.cast_nonneg _
  -- `(q − 1) S ≤ q a ≤ 4 (q − 1) a`, so `S ≤ 4 a`
  have h4 : par.qm * par.a K ≤ (par.qm - 1) * (4 * par.a K) := by
    have hq4 : par.qm ≤ (par.qm - 1) * 4 := by linarith
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hq4 ha
  have hS4 : ∑ k ∈ Ico m (K + 1), (par.a k : ℝ) ≤ 4 * par.a K :=
    le_of_mul_le_mul_left (h.trans h4) hq1
  linarith

/-! ## The radius recursion -/

/-- **The radius recursion.** If the zone radius vanishes at `k₀` and grows by at most `w k` at each
clock `k ≥ k₀`, then at every later clock `K` it is at most `Σ_{k₀ ≤ k < K} w k`. -/
theorem radius_le (R w : ℕ → ℕ) (k₀ : ℕ) (h0 : R k₀ = 0)
    (hstep : ∀ k, k₀ ≤ k → R (k + 1) ≤ R k + w k) :
    ∀ K, k₀ ≤ K → R K ≤ ∑ k ∈ Ico k₀ K, w k := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => rw [h0]; exact Nat.zero_le _
  | succ K hK ih =>
    rw [Finset.sum_Ico_succ_top hK]
    have := hstep K hK
    omega

/-- **A chain cannot cross the collar at `F3`.** Let a ring birth act in the step from PX clock
`j' + 1` to `j' + 2`, let the zone of its frame have radius `R k` (cells) at PX clock `k`, with
`R (j'+2) = 0` and `R (k+1) ≤ R k + w k` where the width read at the pass of clock `k` satisfies
`w k ≤ 3 a_k`; let the final read at the row's clock `K` have width `≤ 3 a_K`. Then the total reach
`R K + w_fin` is `< 12 a_K + 1`, the distance from the principal's booking to a cell outside `ctxG`. -/
theorem chain_short_F3 (R w : ℕ → ℕ) (j' K : ℕ) (hK : j' + 2 ≤ K) (h0 : R (j' + 2) = 0)
    (hstep : ∀ k, j' + 2 ≤ k → R (k + 1) ≤ R k + w k)
    (hw : ∀ k, w k ≤ 3 * QPConstEx.aT k) (wfin : ℕ) (hfin : wfin ≤ 3 * QPConstEx.aT K) :
    R K + wfin < 12 * QPConstEx.aT K + 1 := by
  have h1 := radius_le R w (j' + 2) h0 hstep K hK
  have h2 : ∑ k ∈ Ico (j' + 2) K, w k ≤ ∑ k ∈ Ico (j' + 2) K, 3 * QPConstEx.aT k :=
    Finset.sum_le_sum fun k _ => hw k
  have h3 : ∑ k ∈ Ico (j' + 2) (K + 1), QPConstEx.aT k =
      ∑ k ∈ Ico (j' + 2) K, QPConstEx.aT k + QPConstEx.aT K :=
    Finset.sum_Ico_succ_top hK _
  have h4 := chain_lt_collar_aT (j' + 2) K
  rw [h3] at h4
  rw [← Finset.mul_sum] at h2
  omega

end QUGCbBudget
