import Mathlib

/-! Elementary facts about Mathlib's labelled eigenvalues of Hermitian matrices: scaling,
operator-norm bound, and measurability. -/

noncomputable section
open Matrix Finset Polynomial
namespace WeakLink

private def rootData {n : ℕ} (t : Fin n → ℝ) (z : ℕ) : ℝ := ∏ i, ((z : ℝ) - t i)

private theorem rootData_injOn (n : ℕ) :
    Set.InjOn (rootData (n := n)) {t | Antitone t} := by
  intro a ha b hb hab
  let P (t : Fin n → ℝ) := ∏ i, (X - C (t i))
  have hpoly : P a = P b := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
    rintro _ ⟨z,rfl⟩
    simpa [P, rootData, Polynomial.eval_prod] using congrFun hab z
  have roots (t : Fin n → ℝ) : (P t).roots = (List.ofFn t : Multiset ℝ) := by
    rw [Polynomial.roots_prod]
    · simp [Fin.univ_val_map]
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
  have hp : (List.ofFn a).Perm (List.ofFn b) :=
    Quotient.exact ((roots a).symm.trans ((congrArg Polynomial.roots hpoly).trans (roots b)))
  exact List.ofFn_injective (hp.eq_of_pairwise' (Antitone.sortedGE_ofFn ha).pairwise
    (Antitone.sortedGE_ofFn hb).pairwise)

private theorem measurable_ordered_roots {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (t : Ω → Fin n → ℝ) (hsort : ∀ ω, Antitone (t ω))
    (hdata : Measurable (fun ω => rootData (t ω))) : Measurable t := by
  let s : Set (Fin n → ℝ) := {a | Antitone a}
  have hs : MeasurableSet s := by
    change MeasurableSet {a : Fin n → ℝ | ∀ ⦃i j : Fin n⦄, i ≤ j → a j ≤ a i}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  have hc : Continuous (rootData (n := n)) := by unfold rootData; fun_prop
  let f (ω : Ω) : s := ⟨t ω, hsort ω⟩
  have hem := ContinuousOn.measurableEmbedding hs hc.continuousOn (rootData_injOn n)
  have hf : Measurable f := hem.measurable_comp_iff.mp hdata
  exact measurable_subtype_coe.comp hf

/-- The product over the sorted eigenvalues is the characteristic determinant. -/
private theorem prod_sub_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (x : ℝ) :
    ((∏ j, (x - hA.eigenvalues₀ j) : ℝ) : ℂ) = (Matrix.scalar n (x : ℂ) - A).det := by
  rw [← Matrix.eval_charpoly, hA.charpoly_eq, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  push_cast
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  exact (Equiv.prod_comp e.symm (fun i => (x : ℂ) - (hA.eigenvalues₀ i : ℂ))).symm

/-- Scaling a Hermitian matrix by a positive real scales each eigenvalue, with the same
labelling. -/
theorem eigenvalues_smul {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (s : ℝ) (hs : 0 < s) (hsA : ((s : ℂ) • A).IsHermitian) (k : n) :
    hsA.eigenvalues k = s * hA.eigenvalues k := by
  have key : hsA.eigenvalues₀ = fun i => s * hA.eigenvalues₀ i := by
    apply rootData_injOn _ hsA.eigenvalues₀_antitone
    · intro i j hij
      exact mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hij) hs.le
    · funext z
      apply Complex.ofReal_injective
      have hmat : ∀ c : ℂ, Matrix.scalar n c - (s : ℂ) • A =
          (s : ℂ) • (Matrix.scalar n (c / s) - A) := by
        intro c
        have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
        ext i j
        by_cases h : i = j
        · subst h
          simp [Matrix.scalar_apply, mul_sub]
          field_simp
        · simp [Matrix.scalar_apply, h]
      unfold rootData
      rw [prod_sub_eigenvalues₀ hsA, hmat, Matrix.det_smul, ← Complex.ofReal_div,
        ← prod_sub_eigenvalues₀ hA]
      have : ∀ i, (z : ℝ) - s * hA.eigenvalues₀ i = s * ((z : ℝ) / s - hA.eigenvalues₀ i) := by
        intro i
        field_simp
      simp_rw [this]
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      simp
  unfold Matrix.IsHermitian.eigenvalues
  rw [key]

/-- Eigenvalues are bounded by the L2 operator norm. -/
theorem abs_eigenvalues_le {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (k : n) :
    |hA.eigenvalues k| ≤ ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A‖ := by
  have hv : ‖hA.eigenvectorBasis k‖ = 1 := hA.eigenvectorBasis.orthonormal.1 k
  have heq : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A (hA.eigenvectorBasis k) =
      (hA.eigenvalues k) • hA.eigenvectorBasis k := by
    apply (WithLp.ofLp_injective 2)
    rw [Matrix.ofLp_toEuclideanCLM]
    exact hA.mulVec_eigenvectorBasis k
  have h := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A).le_opNorm (hA.eigenvectorBasis k)
  rw [heq, norm_smul, hv, mul_one, mul_one, Real.norm_eq_abs] at h
  exact h

/-- Eigenvalues of a measurable family of Hermitian matrices are measurable, with
Mathlib's labelling. -/
theorem measurable_eigenvalues {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    (M : Ω → Matrix n n ℂ) (hM : ∀ ω, (M ω).IsHermitian)
    (hmeas : ∀ i j, Measurable fun ω => M ω i j) (k : n) :
    Measurable fun ω => (hM ω).eigenvalues k := by
  let t (ω : Ω) := (hM ω).eigenvalues₀
  have mt : Measurable t := by
    apply measurable_ordered_roots t (fun ω => (hM ω).eigenvalues₀_antitone)
    apply measurable_pi_iff.mpr
    intro z
    have hprod (ω : Ω) : rootData (t ω) z =
        ((Matrix.scalar n (((z : ℝ) : ℂ)) - M ω).det).re := by
      rw [← prod_sub_eigenvalues₀ (hM ω) (z : ℝ), Complex.ofReal_re]
      rfl
    simp_rw [hprod, Matrix.det_apply']
    apply Complex.measurable_re.comp
    refine Finset.measurable_fun_sum _ fun σ _ => ?_
    refine measurable_const.mul (Finset.measurable_fun_prod _ fun i _ => ?_)
    exact measurable_const.sub (hmeas (σ i) i)
  exact mt.eval

end WeakLink