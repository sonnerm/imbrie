import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Rescaling a pair of different positive windows
The shift of each diagonal energy can be chosen separately. The radius change
therefore costs only the centered reference energy, even in a long chain. -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator

namespace QAShell

structure Width (δ δ' R D : ℝ) : Prop where
  left : 0 < δ
  right : 0 < δ'
  one : 1 ≤ R
  lo : δ⁻¹ ≤ R
  hi : δ'⁻¹ ≤ R
  move : |δ' - δ| ≤ D

variable {n : Type*} {δ δ' R D M U : ℝ}

def Energy (g g' : n → ℝ) (M U : ℝ) : Prop :=
  ∃ c d : ℝ, (∀ u, |g' u - g u - c| ≤ M) ∧ ∀ u, |g u - d| ≤ U

theorem Width.inv (w : Width δ δ' R D) :
    |δ'⁻¹ - δ⁻¹| ≤ R^2 * D := by
  have hr := w.left
  have hs := w.right
  rw [show δ'⁻¹ - δ⁻¹ = δ'⁻¹ * δ⁻¹ * (δ - δ') by field_simp,abs_mul,abs_sub_comm δ δ',
    abs_of_pos (by positivity : 0 < δ'⁻¹ * δ⁻¹),sq]
  exact mul_le_mul (mul_le_mul w.hi w.lo (by positivity) (zero_le_one.trans w.one))
    w.move (abs_nonneg _) (mul_self_nonneg _)

theorem Width.shift (w : Width δ δ' R D) {g g' : n → ℝ} (he : Energy g g' M U) :
    ∃ c : ℝ, ∀ u, |g' u / δ' - g u / δ - c| ≤ R*M + R^2*D*U := by
  obtain ⟨c,d,hc,hd⟩ := he
  have hr := w.right
  refine ⟨δ'⁻¹*c + (δ'⁻¹ - δ⁻¹)*d,fun u => ?_⟩
  rw [show g' u / δ' - g u / δ - (δ'⁻¹*c + (δ'⁻¹ - δ⁻¹)*d) =
    δ'⁻¹ * (g' u - g u - c) + (δ'⁻¹ - δ⁻¹) * (g u - d) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos (inv_pos.mpr hr)]
    exact mul_le_mul w.hi (hc u) (abs_nonneg _) (zero_le_one.trans w.one)
  · rw [abs_mul]
    exact mul_le_mul w.inv (hd u) (abs_nonneg _) ((abs_nonneg _).trans w.inv)

theorem Width.pow (w : Width δ δ' R D) {k : ℕ} (hk : k ≤ 3) :
    |(δ'⁻¹)^k - (δ⁻¹)^k| ≤ 3*R^4*D := by
  have hl := inv_pos.mpr w.left
  have hr := inv_pos.mpr w.right
  have hR := zero_lt_one.trans_le w.one
  have hD := (abs_nonneg _).trans w.move
  have h : |δ'⁻¹-δ⁻¹| * (3*R^2) ≤ 3*R^4*D :=
    (mul_le_mul_of_nonneg_right w.inv (by positivity)).trans_eq (by ring)
  have ht : 1 ≤ R^2 := one_le_pow₀ w.one
  have hr2 : R ≤ R^2 := by rw [sq]; exact le_mul_of_one_le_right hR.le w.one
  interval_cases k
  · simp only [pow_zero, sub_self,abs_zero]; positivity
  · simp only [pow_one]
    exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith : 1 ≤ 3 * R^2)).trans h
  · rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos hr hl),mul_comm (δ'⁻¹ + δ⁻¹)]
    exact (mul_le_mul_of_nonneg_left (by linarith [w.hi,w.lo] : δ'⁻¹ + δ⁻¹ ≤ 3*R^2)
      (abs_nonneg _)).trans h
  · rw [show (δ'⁻¹)^3 - (δ⁻¹)^3 = (δ'⁻¹ - δ⁻¹) * ((δ'⁻¹)^2 + δ'⁻¹ * δ⁻¹ + (δ⁻¹)^2) by ring,
      abs_mul, abs_of_pos (by positivity : 0 < (δ'⁻¹)^2 + δ'⁻¹ * δ⁻¹ + (δ⁻¹)^2)]
    refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans h
    linarith [pow_le_pow_left₀ hr.le w.hi 2, pow_le_pow_left₀ hl.le w.lo 2,
      (mul_le_mul w.hi w.lo hl.le hR.le).trans_eq (sq R).symm]

variable [Fintype n] [DecidableEq n]

theorem Width.size (w : Width δ δ' R D) {k : ℕ} (hk : k ≤ 3) (Y : Matrix n n ℂ) :
    ‖((δ⁻¹)^k) • Y‖ ≤ R^3 * ‖Y‖ := by
  have hr := w.left
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) w.lo _).trans
    (pow_le_pow_right₀ w.one hk)) (norm_nonneg _)

theorem Width.numerator (w : Width δ δ' R D) {k : ℕ} (hk : k ≤ 3) (Y Y' : Matrix n n ℂ) :
    ‖((δ'⁻¹)^k) • Y' - ((δ⁻¹)^k) • Y‖ ≤ R^3 * ‖Y'-Y‖ + 3*R^4*D*‖Y‖ := by
  have hr := w.right
  refine (norm_sub_le_norm_sub_add_norm_sub _ (((δ'⁻¹)^k) • Y) _).trans ?_
  rw [← smul_sub,← sub_smul,norm_smul,Real.norm_of_nonneg (by positivity),
    norm_smul,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) w.hi _).trans
    (pow_le_pow_right₀ w.one hk)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (w.pow hk) (norm_nonneg _))

end QAShell
