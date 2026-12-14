import imbrie.CubicTest
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Degrading numerator rates and the finite scale cap -/

noncomputable section
open Filter
open scoped Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FiniteScaleRates

/-- The per-degree numerator rate loses a factor of five sixths per scale. -/
def numeratorRate (a : ℝ) (k : ℕ) : ℝ := a * (5/6:ℝ)^k

theorem numeratorRate_pos {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 < numeratorRate a k := by
  unfold numeratorRate
  positivity

theorem numeratorRate_succ (a : ℝ) (k : ℕ) :
    numeratorRate a (k+1) = (5/6) * numeratorRate a k := by
  simp only [numeratorRate, pow_succ]
  ring

theorem numeratorRate_antitone {a : ℝ} (ha : 0 ≤ a) : Antitone (numeratorRate a) := by
  intro i j h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) ha

/-- The cubic gap floor spends a third of the numerator rate. -/
def rejectionRate (a b t : ℝ) (k : ℕ) : ℝ := numeratorRate a k * t / 3 - b

/-- The strict real cutoff for summability of the degree prices. -/
def realCutoff (a b t : ℝ) : ℝ := Real.log (a*t/(3*b)) / Real.log (6/5)

/-- The last integer scale strictly below the real cutoff, when scale zero
is admissible. Subtracting one also handles an integral real cutoff. -/
def lastScale (a b t : ℝ) : ℕ := ⌈realCutoff a b t⌉₊ - 1

private theorem reciprocal_pow (k : ℕ) : (5/6:ℝ)^k = ((6/5:ℝ)^k)⁻¹ := by
  rw [← inv_pow]
  norm_num

theorem rejectionRate_pos_iff_pow {a b t : ℝ} (hb : 0 < b) (k : ℕ) :
    0 < rejectionRate a b t k ↔ (6/5:ℝ)^k < a*t/(3*b) := by
  have p : 0 < (6/5:ℝ)^k := by positivity
  have identity : a * ((6/5:ℝ)^k)⁻¹ * t / 3 = a*t/(3*(6/5:ℝ)^k) := by
    field_simp
  rw [rejectionRate, sub_pos, numeratorRate, reciprocal_pow, identity,
    lt_div_iff₀ (mul_pos (by norm_num) p), lt_div_iff₀ (by positivity)]
  simp only [mul_assoc, mul_comm]

theorem rejectionRate_pos_iff_realCutoff {a b t : ℝ}
    (hb : 0 < b) (h : 0 < a*t) (k : ℕ) :
    0 < rejectionRate a b t k ↔ (k:ℝ) < realCutoff a b t := by
  have log_pos : 0 < Real.log (6/5) := Real.log_pos (by norm_num)
  rw [rejectionRate_pos_iff_pow hb k, realCutoff, lt_div_iff₀ log_pos, ← Real.log_pow,
    Real.log_lt_log_iff (by positivity) (div_pos h (by positivity))]

theorem admissible_iff_le_lastScale {a b t : ℝ} (hb : 0 < b)
    (start : 3*b < a*t) (k : ℕ) :
    0 < rejectionRate a b t k ↔ k ≤ lastScale a b t := by
  have h : 0 < a*t := (by positivity : 0 < 3*b).trans start
  have cutoff : 0 < realCutoff a b t := by
    apply div_pos (Real.log_pos _) (Real.log_pos (by norm_num))
    exact (one_lt_div₀ (by positivity)).mpr start
  have ceil : 0 < ⌈realCutoff a b t⌉₊ :=
    Nat.lt_ceil.mpr (by simpa using cutoff)
  rw [rejectionRate_pos_iff_realCutoff hb h k, ← Nat.lt_ceil, lastScale]
  omega

/-- Each prescribed scale is eventually admissible, with an explicit
threshold and uniformity over all larger inverse logarithmic couplings. -/
theorem le_lastScale_of_le {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    (ht : (3*b/a)*((6/5:ℝ)^k+1) ≤ t) : k ≤ lastScale a b t := by
  have identity : a * ((3*b/a)*((6/5:ℝ)^k+1)) = 3*b*((6/5:ℝ)^k+1) := by
    field_simp
  have bound := mul_le_mul_of_nonneg_left ht ha.le
  rw [identity] at bound
  have start : 3*b < a*t := by
    have p : 0 < (6/5:ℝ)^k := by positivity
    have increase := mul_lt_mul_of_pos_left (by linarith : (1:ℝ) < (6/5:ℝ)^k+1)
      (by positivity : 0 < 3*b)
    simpa only [mul_one] using increase.trans_le bound
  apply (admissible_iff_le_lastScale hb start k).mp
  rw [rejectionRate_pos_iff_pow hb, lt_div_iff₀ (by positivity)]
  calc
    _ < ((6/5:ℝ)^k+1)*(3*b) := mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
    _ ≤ _ := by simpa only [mul_comm ((6/5:ℝ)^k+1)] using bound

theorem tendsto_lastScale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (lastScale a b) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop ((3*b/a)*((6/5:ℝ)^k+1))] with t ht
  exact le_lastScale_of_le ha hb k ht

/-- The geometric scale length is bounded by a power of the coupling
logarithm throughout the admissible range. -/
theorem scaleLength_lt {a b t : ℝ} (hb : 0 < b) (start : 3*b < a*t)
    {k : ℕ} (hk : k ≤ lastScale a b t) :
    (15/8:ℝ)^k < (a*t/(3*b))^(Real.log (15/8)/Real.log (6/5)) := by
  have x : 0 < a*t/(3*b) := div_pos ((by positivity : 0 < 3*b).trans start) (by positivity)
  have bound := (rejectionRate_pos_iff_realCutoff hb ((by positivity : 0 < 3*b).trans start) k).mp
    ((admissible_iff_le_lastScale hb start k).mpr hk)
  have hlog : 0 < Real.log (15/8) := Real.log_pos (by norm_num)
  have lhs : (15/8:ℝ)^k = Real.exp ((k:ℝ)*Real.log (15/8)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 15/8)]
  rw [lhs, Real.rpow_def_of_pos x, Real.exp_lt_exp]
  exact (mul_lt_mul_of_pos_right bound hlog).trans_eq (by unfold realCutoff; ring)

/-- Install the degrading weight in the physical price structure up to
the finite cap. The weight at the cap remains a positive floor afterwards. -/
def prices {t : ℝ} (p : Prices t) (a b : ℝ) (ha : 0 < a) : Prices t :=
  { p with
    κ := fun k => numeratorRate a (min k (lastScale a b t))
    floor := numeratorRate a (lastScale a b t)
    floor_pos := numeratorRate_pos ha _
    floor_le := fun k => numeratorRate_antitone ha.le (min_le_right k _)
    weight_loss := fun _ _ h => numeratorRate_antitone ha.le (min_le_min_right _ h) }

theorem prices_weight {t : ℝ} (p : Prices t) {a b : ℝ} (ha : 0 < a)
    {k : ℕ} (hk : k ≤ lastScale a b t) :
    (prices p a b ha).κ k = numeratorRate a k := by
  simp [prices, min_eq_left hk]

/-- A term with nonempty contracted support in the physical remainder
already lies below the cube of the scheduled gap floor. -/
theorem term_norm_le_cubic {L : ℕ} {ι : Type} [Fintype ι] {t a b : ℝ}
    (p : Prices t) (ha : 0 < a) {k : ℕ} (hk : k ≤ lastScale a b t)
    (B : BoundedMBL.Multiscale.Hulls L) (R : BoundedMBL.Interaction L ι)
    (budget : ContractedBound B R ((prices p a b ha).κ k * t) (p.strength k))
    (strength : p.strength k ≤ 1) (j : ι) (i : Fin L)
    (hit : atom B i ∈ contracted B (R.region j)) :
    ‖R.term j‖ ≤ (CubicTest.threshold (numeratorRate a k) t
      (contracted B (R.region j)).card)^3 := by
  classical
  let w := (contracted B (R.region j)).card
  let d := numeratorRate a k * t * w
  have cost : Real.exp d * ‖R.term j‖ ≤ p.strength k := by
    have one := (Finset.single_le_sum (f := fun h : ι =>
      if atom B i ∈ contracted B (R.region h) then
        Real.exp ((prices p a b ha).κ k * t * (contracted B (R.region h)).card) *
          ‖R.term h‖ else 0)
      (fun h _ => by split <;> positivity) (Finset.mem_univ j)).trans (budget i)
    simpa [w,d,hit,prices_weight p ha hk] using one
  rw [CubicTest.cube]
  rw [show -numeratorRate a k * t * (w:ℝ) = -d by dsimp [d]; ring]
  apply le_of_mul_le_mul_left _ (Real.exp_pos d)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact cost.trans strength


theorem counted_window_eq (a b t : ℝ) (k w : ℕ) :
    Real.exp (b*w) * CubicTest.threshold (numeratorRate a k) t w =
      Real.exp (-rejectionRate a b t k * w) := by
  rw [CubicTest.threshold, ← Real.exp_add, rejectionRate]
  congr 1
  ring

theorem summable_counted_windows {a b t : ℝ} (hb : 0 < b) (start : 3*b < a*t)
    {k : ℕ} (hk : k ≤ lastScale a b t) :
    Summable (fun w : ℕ => Real.exp (b*w) * CubicTest.threshold (numeratorRate a k) t w) := by
  simp_rw [counted_window_eq, mul_comm (-rejectionRate a b t k), Real.exp_nat_mul]
  refine summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr ?_)
  exact neg_neg_of_pos ((admissible_iff_le_lastScale hb start k).mpr hk)

/-- The uninstalled diagonal can be carried forward only while its
exponential envelope fits under the cubic reference gap floor. -/
theorem diagonal_below_cubic_iff {a c t : ℝ} (ha : 0 < a) (ht : 0 < t) (k w : ℕ) :
    Real.exp (-c*t*k) < CubicTest.threshold (numeratorRate a k) t w ↔
      (w:ℝ) < 3*c*k/numeratorRate a k := by
  have hrate := numeratorRate_pos ha k
  rw [CubicTest.threshold, Real.exp_lt_exp, lt_div_iff₀ hrate]
  constructor <;> intro h
  · have h' : (numeratorRate a k * w / 3) * t < (c*k)*t := by linarith only [h]
    have := (mul_lt_mul_iff_of_pos_right ht).mp h'
    linarith
  · have h' : numeratorRate a k * w / 3 < c*k := by linarith only [h]
    have := mul_lt_mul_of_pos_right h' ht
    linarith

/-- Leaving a margin in the tested degree pays for the full diagonal gap
difference, including the factor of two when comparing two states. -/
theorem diagonal_gap_ratio_le {a c t d : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (k w : ℕ)
    (cap : (w:ℝ) ≤ 3*(c*k-d)/numeratorRate a k)
    (g D : ℝ) (gap : CubicTest.threshold (numeratorRate a k) t w ≤ |g|)
    (diag : |D| ≤ 2*Real.exp (-c*t*k)) :
    |D|/|g| ≤ 2*Real.exp (-d*t) := by
  have rate := numeratorRate_pos ha k
  have h := (le_div_iff₀ rate).mp cap
  have margin : numeratorRate a k * w / 3 ≤ c*k-d := by linarith
  have gp : 0 < |g| := (Real.exp_pos _).trans_le gap
  rw [div_le_iff₀ gp]
  calc
    _ ≤ 2*Real.exp (-c*t*k) := diag
    _ ≤ (2*Real.exp (-d*t))*CubicTest.threshold (numeratorRate a k) t w := by
      rw [CubicTest.threshold, mul_assoc (2:ℝ), ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have ineq := mul_le_mul_of_nonneg_right margin ht
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left gap (by positivity)

/-- A positive exponent margin beats the two endpoint shifts once
the coupling logarithm is large enough. -/
theorem diagonal_gap_ratio_lt_one {a c t d : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (k w : ℕ)
    (cap : (w:ℝ) ≤ 3*(c*k-d)/numeratorRate a k)
    (room : Real.log 2 < d*t) (g D : ℝ)
    (gap : CubicTest.threshold (numeratorRate a k) t w ≤ |g|)
    (diag : |D| ≤ 2*Real.exp (-c*t*k)) :
    |D|/|g| < 1 := by
  refine (diagonal_gap_ratio_le ha ht k w cap g D gap diag).trans_lt ?_
  rw [← Real.exp_log (by norm_num : (0:ℝ) < 2), ← Real.exp_add, Real.exp_lt_one_iff]
  linarith

end ImbrieModel.Multiscale.FiniteScaleRates
