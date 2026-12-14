import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# I1Herm: the algebra behind W12 (Hermiticity of the formal run)

Source: `imbrie/i1_structure.md` 4.6 (W12, proved there in full by induction over the
constructors). This file has the algebraic facts that proof uses, for matrices:
* an odd real function of `ad D` (`D` Hermitian, in its eigenframe a Schur map) sends Hermitian to
  skew-Hermitian;
* `f_δ(x) = χ(x/δ)/x` is odd when `χ` is even;
* `exp` of a skew-Hermitian matrix is unitary.
-/

namespace I1Herm

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Schur map `φ(ad diag e) X = (φ(e_a − e_{a'}) X_{a a'})`. -/
def schur (e : n → ℝ) (φ : ℝ → ℂ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun a a' => φ (e a - e a') * X a a'

omit [Fintype n] [DecidableEq n] in
theorem schur_odd_skew (e : n → ℝ) (f : ℝ → ℝ) (hf : ∀ x, f (-x) = -f x) {X : Matrix n n ℂ}
    (hX : X.IsHermitian) :
    (schur e (fun x => (f x : ℂ)) X)ᴴ = -schur e (fun x => (f x : ℂ)) X := by
  ext a a'
  have h1 : star (X a' a) = X a a' := hX.apply a a'
  have h2 : f (e a' - e a) = -f (e a - e a') := by rw [← hf (e a - e a'), neg_sub]
  rw [Matrix.neg_apply, conjTranspose_apply]
  simp only [schur, of_apply]
  rw [star_mul', h1, h2, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_neg, neg_mul]

/-- `f_δ(x) = χ(x/δ)/x` is odd when `χ` is even. -/
theorem fdelta_odd (χ : ℝ → ℝ) (hχ : ∀ x, χ (-x) = χ x) (δ : ℝ) (x : ℝ) :
    χ (-x / δ) / (-x) = -(χ (x / δ) / x) := by
  rw [neg_div, hχ, div_neg]

theorem exp_skew_unitary {A : Matrix n n ℂ} (hA : Aᴴ = -A) :
    NormedSpace.exp A ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hA,
    ← Matrix.exp_add_of_commute A (-A) (Commute.neg_right (Commute.refl A)), add_neg_cancel,
    NormedSpace.exp_zero]

end I1Herm
