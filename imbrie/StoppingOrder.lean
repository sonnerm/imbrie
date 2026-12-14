import imbrie.ScaleClass

/-! # Stopping accuracy from the graded contraction schedule

At a positive logarithmic coupling parameter t, the area factor L is paid
once the scale index reaches 2 log(1+L)/(gain*t). A later index can be
chosen to finish core repairs without sacrificing the error bound.
-/

noncomputable section
open Filter
open scoped Topology
namespace ImbrieModel.Multiscale

def stoppingOrder {t : ℝ} (p : Prices t) (L : ℕ) : ℕ :=
  ⌈2 * Real.log (1 + (L:ℝ)) / (p.gain*t)⌉₊

theorem strength_le_exp {t : ℝ} (p : Prices t) (k : ℕ) :
    p.strength k ≤ max 0 (p.strength 0) * Real.exp (-(p.gain*t)*(k:ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine (p.contract k).trans ((mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le).trans_eq ?_)
    rw [mul_assoc, ← Real.exp_add]
    push_cast
    congr 2
    ring

/-- Choosing any index at least the stopping order pays two powers of box length. -/
theorem strength_at_stop {t : ℝ} (p : Prices t) (ht : 0 < t) {k L : ℕ}
    (late : stoppingOrder p L ≤ k) :
    p.strength k ≤ max 0 (p.strength 0) / (1+(L:ℝ))^2 := by
  have pos : 0 < p.gain*t := mul_pos p.gain_pos ht
  have ceil : 2*Real.log (1+(L:ℝ))/(p.gain*t) ≤ (k:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr late)
  have price := (div_le_iff₀ pos).mp ceil
  have expo : Real.exp (-(p.gain*t)*(k:ℝ)) ≤ Real.exp (-(2*Real.log (1+(L:ℝ)))) :=
    Real.exp_le_exp.mpr (by linarith)
  refine (strength_le_exp p k).trans ((mul_le_mul_of_nonneg_left expo (le_max_left _ _)).trans_eq ?_)
  rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (by positivity), sq, div_eq_mul_inv]

theorem extensive_stop_decay (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun L : ℕ => (L:ℝ)*(c / (1+(L:ℝ))^2)) atTop (𝓝 0) := by
  have lim : Tendsto (fun L : ℕ => c * (1 / ((L:ℝ)+1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply squeeze_zero (fun L => by positivity) _ lim
  intro L
  have h : 0 < 1+(L:ℝ) := by positivity
  rw [add_comm (L:ℝ) 1]
  field_simp
  nlinarith

end ImbrieModel.Multiscale
