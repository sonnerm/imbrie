import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Fourier multipliers for a diagonal Hamiltonian -/

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.Sylvester

variable {n : Type*} [Fintype n] [DecidableEq n]

private def wave (t x : ℝ) : ℂ := Complex.exp (Complex.I*(t*x:ℝ))

private theorem wave_add (t x y : ℝ) : wave t (x+y)=wave t x*wave t y := by
  simp [wave,mul_add,Complex.exp_add]

private theorem wave_sub (t x y : ℝ) : wave t (x-y)=wave t x*wave (-t) y := by
  rw [sub_eq_add_neg,wave_add]; simp [wave]

private theorem wave_norm (t x : ℝ) : ‖wave t x‖=1 := Complex.norm_exp_I_mul_ofReal _

private def phase (e : n → ℝ) (t : ℝ) : Matrix n n ℂ := diagonal fun i => wave t (e i)

private theorem phase_norm (e : n → ℝ) (t : ℝ) : ‖phase e t‖ ≤ 1 := by
  rw [phase,Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => (wave_norm ..).le)

def orbit (e : n → ℝ) (T : Matrix n n ℂ) (t : ℝ) := phase e t*T*phase e (-t)

private theorem orbit_entry (e : n → ℝ) (T : Matrix n n ℂ) (t : ℝ) (i j : n) :
    orbit e T t i j=wave t (e i-e j)*T i j := by
  simp only [orbit,phase,mul_diagonal,diagonal_mul,wave_sub]; ring

private theorem orbit_norm (e : n → ℝ) (T : Matrix n n ℂ) (t : ℝ) : ‖orbit e T t‖ ≤ ‖T‖ := by
  calc
    _ ≤ (‖phase e t‖*‖T‖)*‖phase e (-t)‖ :=
      (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))
    _ ≤ (1*‖T‖)*1 := by gcongr <;> apply phase_norm
    _ = _ := by ring

/-- The time kernel includes the Fourier normalization. -/
def filter (k : ℝ → ℂ) (e : n → ℝ) (T : Matrix n n ℂ) := ∫ t, k t • orbit e T t

private theorem integrable_orbit (k : ℝ → ℂ) (hk : Integrable k) (e : n → ℝ) (T : Matrix n n ℂ) :
    Integrable (fun t => k t • orbit e T t) := by
  have cont : Continuous (orbit e T) := continuous_matrix fun i j => by
    simp only [orbit_entry,wave]; fun_prop
  apply (hk.norm.mul_const ‖T‖).mono' (hk.aestronglyMeasurable.smul cont.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun t => by
    change ‖k t • orbit e T t‖ ≤ _
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (orbit_norm ..) (norm_nonneg _)

theorem filter_norm (k : ℝ → ℂ) (hk : Integrable k) (e : n → ℝ) (T : Matrix n n ℂ) :
    ‖filter k e T‖ ≤ (∫ t, ‖k t‖)*‖T‖ := by
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hk.norm.mul_const _)
  exact Filter.Eventually.of_forall fun t => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (orbit_norm ..) (norm_nonneg _)

theorem filter_entry (k : ℝ → ℂ) (hk : Integrable k) (e : n → ℝ) (T : Matrix n n ℂ) (i j : n) :
    filter k e T i j = (∫ t, k t*Complex.exp (Complex.I*(t*(e i-e j):ℝ)))*T i j := by
  let ev := (Matrix.entryLinearMap ℝ ℂ i j : Matrix n n ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap
  have push := (ev.integral_comp_comm (integrable_orbit k hk e T)).symm
  change filter k e T i j = ∫ t, k t*(orbit e T t i j) at push
  rw [push,← integral_mul_const]; simp only [orbit_entry,wave,mul_assoc]

end BoundedMBL.Sylvester
