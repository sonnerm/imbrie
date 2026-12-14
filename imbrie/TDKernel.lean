import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# TD: Schur maps and the Fourier criterion (`fixcpe:kernel`)

Setting: `E = diagonal e`, Schur map `schur e φ X = fun u v => φ (e u - e v) * X u v`
(`= φ(ad E) X`), operator norm = `Matrix.Norms.L2Operator`.

## Proved
* K3 (Fourier criterion): `TD.fourier_criterion`. Core: `TD.schur_exp_eq` (`x ↦ e^{itx}` is the
  unitary conjugation `X ↦ e^{itE} X e^{-itE}`), `TD.schur_integral_bound` (a Bochner integral of
  Schur maps).
-/

open MeasureTheory Complex
open scoped Matrix Matrix.Norms.L2Operator ENNReal NNReal

namespace TD

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Schur map `φ(ad E) X` for `E = diagonal e`. -/
def schur (e : n → ℝ) (φ : ℝ → ℂ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun u v => φ (e u - e v) * X u v

theorem schur_integral_bound {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (a : Ω → ℂ) (ψ : Ω → ℝ → ℂ) (φ : ℝ → ℂ) (w : Ω → ℝ≥0∞) (M : ℝ≥0) (e : n → ℝ)
    (X : Matrix n n ℂ)
    (hint : ∀ x, Integrable (fun ω => a ω * ψ ω x) ρ)
    (hrep : ∀ x, φ x = ∫ ω, a ω * ψ ω x ∂ρ)
    (hw : ∀ᵐ ω ∂ρ, ‖a ω • schur e (ψ ω) X‖ₑ ≤ w ω * ‖X‖ₑ)
    (hM : ∫⁻ ω, w ω ∂ρ ≤ M) :
    ‖schur e φ X‖ ≤ M * ‖X‖ := by
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℂ _
  set F : Ω → Matrix n n ℂ := fun ω => a ω • schur e (ψ ω) X with hFdef
  set G : n → n → Ω → Matrix n n ℂ := fun i j ω =>
    (a ω * ψ ω (e i - e j) * X i j) • Matrix.single i j (1 : ℂ) with hGdef
  have hGint : ∀ i j, Integrable (G i j) ρ := fun i j =>
    ((hint _).mul_const _).smul_const _
  have hF : F = fun ω => ∑ i, ∑ j, G i j ω := by
    funext ω
    ext i j
    simp [F, G, schur, Matrix.sum_apply, Matrix.single_apply, mul_assoc, ite_and]
  have hFint : Integrable F ρ := by
    rw [hF]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hGint i j
  have hS : schur e φ X = ∫ ω, F ω ∂ρ := by
    rw [hF, integral_finsetSum (f := fun i ω => ∑ j, G i j ω) _
      fun i _ => integrable_finsetSum _ fun j _ => hGint i j]
    have hGj : ∀ i, ∫ ω, ∑ j, G i j ω ∂ρ = ∑ j, ∫ ω, G i j ω ∂ρ := fun i =>
      integral_finsetSum (f := fun j ω => G i j ω) _ fun j _ => hGint i j
    simp_rw [hGj, hGdef, integral_smul_const, integral_mul_const, ← hrep]
    ext i j
    simp [schur, Matrix.sum_apply, Matrix.single_apply, ite_and]
  have h1 : ‖schur e φ X‖ₑ ≤ (M : ℝ≥0∞) * ‖X‖ₑ := by
    rw [hS]
    calc ‖∫ ω, F ω ∂ρ‖ₑ ≤ ∫⁻ ω, ‖F ω‖ₑ ∂ρ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ ω, w ω * ‖X‖ₑ ∂ρ := lintegral_mono_ae hw
      _ = (∫⁻ ω, w ω ∂ρ) * ‖X‖ₑ := lintegral_mul_const' _ _ enorm_ne_top
      _ ≤ M * ‖X‖ₑ := by gcongr
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h1
  exact_mod_cast h1

lemma norm_cexp_I (t x : ℝ) : ‖cexp (I * t * x)‖ = 1 := by
  have : I * t * x = ((t * x : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- The Schur map of `x ↦ e^{itx}` is the unitary conjugation `X ↦ e^{itE} X e^{-itE}`;
in particular it does not increase the operator norm. -/
theorem schur_exp_eq (e : n → ℝ) (t : ℝ) (X : Matrix n n ℂ) :
    schur e (fun x => cexp (I * t * x)) X =
      Matrix.diagonal (fun u => cexp (I * t * e u)) * X *
        (Matrix.diagonal (fun u => cexp (I * t * e u)))ᴴ := by
  ext u v
  simp only [schur, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.diagonal_conjTranspose]
  simp only [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  rw [show I * t * ((e u - e v : ℝ) : ℂ) = I * t * e u + -I * t * e v by push_cast; ring,
    Complex.exp_add]
  ring

theorem schur_exp_norm_le (e : n → ℝ) (t : ℝ) (X : Matrix n n ℂ) :
    ‖schur e (fun x => cexp (I * t * x)) X‖ ≤ ‖X‖ := by
  rw [schur_exp_eq]
  set U : Matrix n n ℂ := Matrix.diagonal (fun u => cexp (I * t * e u))
  have hU : ‖U‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun u => ?_
    rw [norm_cexp_I]
  calc ‖U * X * Uᴴ‖ ≤ ‖U‖ * ‖X‖ * ‖Uᴴ‖ :=
        (Matrix.l2_opNorm_mul _ _).trans (by gcongr; exact Matrix.l2_opNorm_mul _ _)
    _ ≤ 1 * ‖X‖ * 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]; gcongr
    _ = ‖X‖ := by ring

/-- **K3 (Fourier criterion).** -/
theorem fourier_criterion (e : n → ℝ) (φ : ℝ → ℂ) (k : ℝ → ℂ) (hk : Integrable k)
    (hφ : ∀ x : ℝ, φ x = ∫ t, k t * cexp (I * t * x)) (X : Matrix n n ℂ) :
    ‖schur e φ X‖ ≤ (∫ t, ‖k t‖) * ‖X‖ := by
  have h := schur_integral_bound volume k (fun t x => cexp (I * t * x)) φ
    (fun t => ‖k t‖ₑ) (Real.toNNReal (∫ t, ‖k t‖)) e X
    (fun x => hk.mul_bdd (by fun_prop) (Filter.Eventually.of_forall fun t =>
      (norm_cexp_I t x).le)) hφ
    (Filter.Eventually.of_forall fun t => by
      rw [enorm_smul]
      gcongr
      rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ENNReal.coe_le_coe]
      exact_mod_cast schur_exp_norm_le e t X)
    (by rw [← ofReal_integral_norm_eq_lintegral_enorm hk]; rfl)
  rwa [Real.coe_toNNReal _ (integral_nonneg fun t => norm_nonneg _)] at h

end TD
