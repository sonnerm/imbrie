import imbrie.ext.weak_link.Krylov
import imbrie.ext.weak_link.Translation

/-!
# Small eigenvalue gaps occupy a small part of the cube

For an affine-linear family `Λ θ` of Hermitian matrices on the cube `[-1,1]^ι` that is diagonal
with separated entries at one point, the set of `θ` where two eigenvalues of `Λ θ` are closer
than `γ` has small volume (`volume_gap_le`). The proof bounds the Krylov determinant by an
eigenvalue difference (`norm_det_Kry_le`) and applies the translation trick
(`volume_cube_poly_le`) to the Krylov determinant, which is a polynomial along lines.
-/

namespace WeakLink

open MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator

/-- Entries of powers of a matrix with measurable entries are measurable. -/
theorem measurable_pow_apply {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    (M : Ω → Matrix n n ℂ) (hmeas : ∀ i j, Measurable fun ω => M ω i j) (k : ℕ) :
    ∀ i j, Measurable fun ω => (M ω ^ k) i j := by
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero]
    exact measurable_const
  | succ k ih =>
    intro i j
    simp only [pow_succ, Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun l _ => (ih i l).mul (hmeas l j)

/-- The Krylov determinant of a matrix with measurable entries is measurable. -/
theorem measurable_det_Kry {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    (M : Ω → Matrix n n ℂ) (hmeas : ∀ i j, Measurable fun ω => M ω i j) :
    Measurable fun ω => (TFIM.Kry (M ω) (fun _ => (1 : ℂ))).det := by
  simp only [Matrix.det_apply', TFIM.Kry_apply, Matrix.mulVec, dotProduct, mul_one]
  refine Finset.measurable_fun_sum _ fun σ _ => ?_
  refine measurable_const.mul (Finset.measurable_fun_prod _ fun i _ => ?_)
  exact Finset.measurable_fun_sum _ fun l _ => measurable_pow_apply M hmeas _ _ _

/-- For an affine-linear measurable family of Hermitian matrices on the cube that is
diagonal with `g`-separated entries at one point of the cube, two eigenvalues are closer
than `γ` only on a small part of the cube. -/
theorem volume_gap_le {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (Λ : (ι → ℝ) → Matrix n n ℂ) (hH : ∀ θ, (Λ θ).IsHermitian)
    (hmeas : ∀ i j, Measurable fun θ => Λ θ i j)
    (hadd : ∀ (y v : ι → ℝ) (r : ℝ), Λ (y + r • v) = Λ y + (r : ℂ) • Λ v)
    (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ θ ∈ Set.pi Set.univ (fun _ : ι => Set.Icc (-1 : ℝ) 1), ‖Λ θ‖ ≤ B)
    (v₀ : ι → ℝ) (hv₀ : ∀ i, |v₀ i| ≤ 1) (f : n → ℝ)
    (hdiag : Λ v₀ = Matrix.diagonal (fun s => ((f s : ℝ) : ℂ)))
    (g : ℝ) (hg : 0 < g) (hsep : ∀ s t, s ≠ t → g ≤ |f s - f t|)
    (hcard : 2 ≤ Fintype.card n) (γ : ℝ) (hγ : 0 ≤ γ) :
    volume ({θ : ι → ℝ | ∃ j k, j ≠ k ∧
        |(hH θ).eigenvalues j - (hH θ).eigenvalues k| < γ} ∩
      Set.pi Set.univ (fun _ : ι => Set.Icc (-1 : ℝ) 1)) ≤
      (4 : ℝ≥0∞) ^ Fintype.card ι *
        ENNReal.ofReal (2 * (Fintype.card n * (Fintype.card n - 1) / 2 : ℕ) *
          (((Fintype.card n : ℝ) ^ Fintype.card n *
              (2 * B) ^ (Fintype.card n * (Fintype.card n - 1) / 2 - 1) * γ) /
            g ^ (Fintype.card n * (Fintype.card n - 1) / 2)) ^
            ((1 : ℝ) / (Fintype.card n * (Fintype.card n - 1) / 2 : ℕ))) := by
  have hd : 1 ≤ Fintype.card n * (Fintype.card n - 1) / 2 :=
    Nat.div_pos (by simpa using Nat.mul_le_mul hcard (show 1 ≤ Fintype.card n - 1 by omega))
      two_pos
  have hF := measurable_det_Kry Λ hmeas
  have h2B : (0 : ℝ) ≤ 2 * B := mul_nonneg zero_le_two hB0
  have hNN : (0 : ℝ) ≤ (Fintype.card n : ℝ) ^ Fintype.card n :=
    pow_nonneg (Nat.cast_nonneg _) _
  have ht : 0 ≤ (Fintype.card n : ℝ) ^ Fintype.card n *
      (2 * B) ^ (Fintype.card n * (Fintype.card n - 1) / 2 - 1) * γ :=
    mul_nonneg (mul_nonneg hNN (pow_nonneg h2B _)) hγ
  refine le_trans (measure_mono ?_)
    (volume_cube_poly_le (fun θ => (TFIM.Kry (Λ θ) (fun _ => (1 : ℂ))).det) hF v₀ hv₀
      (Fintype.card n * (Fintype.card n - 1) / 2) hd _ _ (pow_pos hg _) ht ?_)
  · rintro θ ⟨⟨j, k, hjk, hlt⟩, hθ⟩
    refine ⟨?_, hθ⟩
    change ‖(TFIM.Kry (Λ θ) (fun _ => (1 : ℂ))).det‖ ≤ _
    refine (norm_det_Kry_le (Λ θ) (hH θ) j k hjk).trans ?_
    have hΛ : 2 * ‖Λ θ‖ ≤ 2 * B := by linarith [hB θ hθ]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg zero_le_two (norm_nonneg _)) hΛ _) hNN)
      hlt.le (abs_nonneg _) (mul_nonneg hNN (pow_nonneg h2B _))
  · intro y
    obtain ⟨p, hp1, hp2, hp3⟩ := exists_poly_det_Kry (Λ y) (Λ v₀) (fun _ => (1 : ℂ))
    refine ⟨p, hp1, ?_, fun r => ?_⟩
    · rw [hp2, hdiag]
      refine le_norm_det_Kry_diagonal _ g hg.le fun s t hst => ?_
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hsep s t hst
    · rw [hp3, ← hadd]

end WeakLink