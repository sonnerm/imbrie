import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# I1Reach: the arithmetic of the reach recursion

Source: `imbrie/i1_structure.md` 5.3–5.4 ((X2-RS): `h_k := h_{k−1} + (C_inv + K_cmp + 3) a_k ≤ H_par a_k` under
(R3)). LEAN-abs: a geometric schedule `a` with `q_- a_j ≤ a_{j+1}`, real constants.
-/

namespace I1Reach

open Finset

/-- A geometric schedule: `a_j > 0`, `q_- a_j ≤ a_{j+1}` with `q_- > 1`. -/
structure Sched (a : ℕ → ℝ) (qm : ℝ) : Prop where
  pos : ∀ j, 0 < a j
  qm_gt : 1 < qm
  lo : ∀ j, qm * a j ≤ a (j + 1)

/-- `Σ_{j ≤ k} a_j ≤ a_k q_- /(q_- − 1)`. -/
theorem sum_le {a : ℕ → ℝ} {qm : ℝ} (hs : Sched a qm) (k : ℕ) :
    ∑ j ∈ range (k + 1), a j ≤ a k * qm / (qm - 1) := by
  have h1 : 0 < qm - 1 := sub_pos.2 hs.qm_gt
  induction k with
  | zero =>
    rw [sum_range_succ, sum_range_zero, zero_add, le_div_iff₀ h1]
    exact mul_le_mul_of_nonneg_left (sub_le_self qm zero_le_one) (hs.pos 0).le
  | succ k ih =>
    rw [le_div_iff₀ h1] at ih
    rw [sum_range_succ, le_div_iff₀ h1, add_mul, mul_sub_one (a (k + 1))]
    have hlo : a k * qm ≤ a (k + 1) := by rw [mul_comm]; exact hs.lo k
    have h2 : (∑ x ∈ range (k + 1), a x) * (qm - 1) ≤ a (k + 1) := ih.trans hlo
    exact (add_le_add h2 le_rfl).trans_eq (add_sub_cancel _ _)

/-- The reach `h_k = c Σ_{j ≤ k} a_j`, `c = C_inv + K_cmp + 3`. -/
def reach (a : ℕ → ℝ) (c : ℝ) (k : ℕ) : ℝ := c * ∑ j ∈ range (k + 1), a j

/-- (R3) gives `h_k ≤ H_par a_k`. -/
theorem reach_le {a : ℕ → ℝ} {qm c H : ℝ} (hs : Sched a qm) (hc : 0 ≤ c)
    (hH : c * qm / (qm - 1) ≤ H) (k : ℕ) : reach a c k ≤ H * a k := by
  calc reach a c k = c * ∑ j ∈ range (k + 1), a j := rfl
    _ ≤ c * (a k * qm / (qm - 1)) := mul_le_mul_of_nonneg_left (sum_le hs k) hc
    _ = c * qm / (qm - 1) * a k := by rw [mul_div_assoc', mul_left_comm, div_mul_eq_mul_div, mul_comm (a k)]
    _ ≤ H * a k := mul_le_mul_of_nonneg_right hH (hs.pos k).le

end I1Reach
