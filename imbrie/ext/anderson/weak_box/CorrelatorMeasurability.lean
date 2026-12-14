import imbrie.ext.anderson.weak_box.FiniteVolumeLaw

/-! A polynomial can set the phase of each eigenvector independently. This gives the
absolute correlator as a supremum of continuous functions of the site potentials. -/
open Polynomial Complex MeasureTheory
open scoped Polynomial
noncomputable section
namespace Anderson

private def polynomialEvolution {L : ℕ} (p : ℝ[X]) (v : Fin L → ℝ) (x y : Fin L) : ℂ :=
  NormedSpace.exp (Complex.I • ((aeval (oneParticle v) p).map Complex.ofReal)) x y

private theorem polynomialEvolution_spectral {L : ℕ} (p : ℝ[X])
    (v : Fin L → ℝ) (x y : Fin L) :
    polynomialEvolution p v x y =
      ∑ k, (((eigenbasis v).val x k * (eigenbasis v).val y k : ℝ) : ℂ) *
        Complex.exp (((p.eval ((oneParticle_isHermitian v).eigenvalues k) : ℝ) : ℂ) * I) := by
  let f : Matrix (Fin L) (Fin L) ℝ →+* Matrix (Fin L) (Fin L) ℂ := Complex.ofRealHom.mapMatrix
  let w := eigenbasis v
  let u := Units.map f.toMonoidHom (Unitary.toUnits w)
  let e := (oneParticle_isHermitian v).eigenvalues
  have hr : aeval (oneParticle v) p = w.val * Matrix.diagonal (fun i => p.eval (e i)) * star w.val := by
    rw [← cfc_polynomial p (oneParticle v) (show IsSelfAdjoint (oneParticle v) from oneParticle_isHermitian v),
      (oneParticle_isHermitian v).cfc_eq]
    rfl
  have hd : f (Matrix.diagonal (fun i => p.eval (e i))) =
      Matrix.diagonal (fun k => ((p.eval (e k) : ℝ) : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [f, Matrix.diagonal, h]
  have hdiag : f (aeval (oneParticle v) p) = (u : Matrix _ _ ℂ) *
      Matrix.diagonal (fun k => ((p.eval (e k) : ℝ) : ℂ)) * (↑(u⁻¹) : Matrix _ _ ℂ) := by
    change f (aeval (oneParticle v) p) = f w.val * _ * f (star w.val)
    rw [← hd, ← map_mul, ← map_mul, ← hr]
  change NormedSpace.exp (I • f (aeval (oneParticle v) p)) x y = _
  rw [hdiag, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul,
    Matrix.exp_units_conj, Matrix.exp_diagonal, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  change ((w.val x k : ℂ) * Complex.exp (I * ((p.eval (e k) : ℝ) : ℂ))) * ((star w.val k y : ℝ) : ℂ) =
    (((w.val x k * w.val y k : ℝ) : ℂ) * Complex.exp (((p.eval (e k) : ℝ) : ℂ) * I))
  simp [mul_comm, mul_assoc]

open scoped Matrix.Norms.Operator in
private theorem continuous_polynomialEvolution {L : ℕ} (p : ℝ[X]) (x y : Fin L) :
    Continuous (fun v : Fin L → ℝ => polynomialEvolution p v x y) := by
  have hH : Continuous (oneParticle (L := L)) := by
    apply continuous_matrix
    intro i j
    by_cases h : i = j <;> simp [oneParticle, h] <;> fun_prop
  have hP := p.continuous_aeval.comp hH
  have hC : Continuous (fun v : Fin L → ℝ => (aeval (oneParticle v) p).map Complex.ofReal) := by
    apply continuous_matrix
    intro i j
    exact Complex.continuous_ofReal.comp (hP.matrix_elem i j)
  exact (NormedSpace.exp_continuous.comp (hC.const_smul I)).matrix_elem x y

private theorem norm_polynomialEvolution_le {L : ℕ} (p : ℝ[X])
    (v : Fin L → ℝ) (x y : Fin L) :
    ‖polynomialEvolution p v x y‖ ≤ eigenfunctionCorrelator v x y := by
  rw [polynomialEvolution_spectral]
  apply (norm_sum_le _ _).trans
  simp [eigenfunctionCorrelator, Complex.norm_exp, abs_mul]

private theorem exists_polynomialEvolution_eq {L : ℕ} (v : Fin L → ℝ) (x y : Fin L) :
    ∃ p : ℝ[X], ‖polynomialEvolution p v x y‖ = eigenfunctionCorrelator v x y := by
  let e := (oneParticle_isHermitian v).eigenvalues
  let a (k : Fin L) := (eigenbasis v).val x k * (eigenbasis v).val y k
  let phaseValue (k : Fin L) : ℝ := if 0 ≤ a k then 0 else Real.pi
  let p := Lagrange.interpolate Finset.univ e phaseValue
  have hi (k : Fin L) : p.eval (e k) = phaseValue k :=
    Lagrange.eval_interpolate_at_node phaseValue (oneParticle_eigenvalues_injective v).injOn (Finset.mem_univ k)
  have hs (k : Fin L) : (a k : ℂ) * Complex.exp (((p.eval (e k) : ℝ) : ℂ) * I) = (|a k| : ℝ) := by
    rw [hi]
    by_cases h : 0 ≤ a k
    · simp [phaseValue, h, abs_of_nonneg h]
    · simp [phaseValue, h, Complex.exp_pi_mul_I, abs_of_neg (lt_of_not_ge h)]
  refine ⟨p, ?_⟩
  rw [polynomialEvolution_spectral]
  change ‖∑ k, (a k : ℂ) * Complex.exp (((p.eval (e k) : ℝ) : ℂ) * I)‖ = ∑ k, |a k|
  simp_rw [hs]
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (a i))]

theorem lowerSemicontinuous_eigenfunctionCorrelator {L : ℕ} (x y : Fin L) :
    LowerSemicontinuous (fun v : Fin L → ℝ => eigenfunctionCorrelator v x y) := by
  let f (p : ℝ[X]) (v : Fin L → ℝ) := ‖polynomialEvolution p v x y‖
  have hb (v : Fin L → ℝ) : BddAbove (Set.range fun p => f p v) :=
    ⟨eigenfunctionCorrelator v x y, fun _ ⟨p, hp⟩ => hp ▸ norm_polynomialEvolution_le p v x y⟩
  have he (v : Fin L → ℝ) : eigenfunctionCorrelator v x y = ⨆ p, f p v := by
    apply le_antisymm
    · obtain ⟨p,hp⟩ := exists_polynomialEvolution_eq v x y
      exact hp ▸ le_ciSup (hb v) p
    · exact ciSup_le fun p => norm_polynomialEvolution_le p v x y
  simp_rw [he]
  exact lowerSemicontinuous_ciSup hb fun p => (continuous_polynomialEvolution p x y).norm.lowerSemicontinuous

theorem measurable_eigenfunctionCorrelator {L : ℕ} (x y : Fin L) :
    Measurable (fun v : Fin L → ℝ => eigenfunctionCorrelator v x y) :=
  (lowerSemicontinuous_eigenfunctionCorrelator x y).measurable

theorem eigenfunctionCorrelator_nonneg {L : ℕ} (v : Fin L → ℝ) (x y : Fin L) :
    0 ≤ eigenfunctionCorrelator v x y :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem integrable_eigenfunctionCorrelator {L : ℕ} (μ : Measure (Fin L → ℝ))
    [IsFiniteMeasure μ] (x y : Fin L) :
    Integrable (fun v => eigenfunctionCorrelator v x y) μ := by
  apply (integrable_const (1 : ℝ)).mono' (measurable_eigenfunctionCorrelator x y).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro v
  simpa only [Real.norm_eq_abs, abs_of_nonneg (eigenfunctionCorrelator_nonneg v x y)] using
    eigenfunctionCorrelator_le_one v x y

/-- The ordinary finite product expectation of Q also suffices for the repository predicate. -/
theorem dynamicalLocalization_of_mean_correlator_bound (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ L (x y : Fin L),
      (∫ v, eigenfunctionCorrelator v x y ∂(Measure.pi (fun _ : Fin L => ν))) ≤
        A * q ^ Nat.dist x.val y.val) : DynamicalLocalization ν := by
  apply dynamicalLocalization_of_correlator_bound ν hA hq hq1
  intro L x y
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_eigenfunctionCorrelator _ x y)
    (Filter.Eventually.of_forall fun v => eigenfunctionCorrelator_nonneg v x y)]
  exact ENNReal.ofReal_le_ofReal (hbound L x y)

theorem eigenfunctionCorrelator_comm {L : ℕ} (v : Fin L → ℝ) (x y : Fin L) :
    eigenfunctionCorrelator v x y = eigenfunctionCorrelator v y x := by
  simp only [eigenfunctionCorrelator, mul_comm]

theorem eigenfunctionCorrelator_self {L : ℕ} (v : Fin L → ℝ) (x : Fin L) :
    eigenfunctionCorrelator v x x = 1 := by
  unfold eigenfunctionCorrelator
  have h (a : ℝ) : |a * a| = a ^ 2 := by rw [← sq, abs_of_nonneg (sq_nonneg a)]
  simp only [h]
  exact (weightsOfBasis (eigenbasis v)).col x

/-- A bound for distinct ordered sites suffices. A prefactor at least one covers the diagonal. -/
theorem dynamicalLocalization_of_ordered_mean_correlator_bound (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {A q : ℝ} (hA : 1 ≤ A) (hq : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ L (x y : Fin L), x < y →
      (∫ v, eigenfunctionCorrelator v x y ∂(Measure.pi (fun _ : Fin L => ν))) ≤
        A * q ^ (y.val - x.val)) : DynamicalLocalization ν := by
  apply dynamicalLocalization_of_mean_correlator_bound ν (zero_le_one.trans hA) hq hq1
  intro L x y
  rcases lt_trichotomy x y with h | rfl | h
  · rw [Nat.dist_eq_sub_of_le h.le]
    exact hbound L x y h
  · simpa [eigenfunctionCorrelator_self] using hA
  · simp_rw [eigenfunctionCorrelator_comm _ x y]
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h.le]
    exact hbound L y x h

end Anderson
