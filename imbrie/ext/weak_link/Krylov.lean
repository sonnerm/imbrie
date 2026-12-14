import imbrie.ext.common.Krylov

/-!
# Quantitative bounds on Krylov determinants

For the Krylov matrix `TFIM.Kry A v` (columns `A ^ k *ᵥ v`):

* `norm_det_Kry_le`: for Hermitian `A` and the all-ones vector the determinant is bounded by a
  constant times any eigenvalue difference;
* `exists_poly_det_Kry`: along a line `A₀ + r • A₁` the determinant is a polynomial in `r` of
  degree at most `d = N (N - 1) / 2` with top coefficient the Krylov determinant of `A₁`;
* `le_norm_det_Kry_diagonal`: for a diagonal matrix with `g`-separated entries the determinant
  is at least `g ^ d`.
-/

namespace WeakLink

open Matrix
open scoped Matrix.Norms.L2Operator

/-- The number of pairs `i < j` in `Fin N`. -/
theorem card_pairs (N : ℕ) :
    ((Finset.univ : Finset (Fin N)).sigma fun i => Finset.Ioi i).card = N * (N - 1) / 2 := by
  rw [Finset.card_sigma]
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => N - 1 - i) N, Finset.sum_range_reflect (fun i => i) N,
    Finset.sum_range_id]

/-- The Krylov determinant of a diagonal matrix is a Vandermonde determinant. -/
theorem det_Kry_diagonal {n : Type*} [Fintype n] [DecidableEq n] (f c : n → ℂ) :
    (TFIM.Kry (Matrix.diagonal f) c).det =
      (∏ s, c s) * ∏ p ∈ (Finset.univ : Finset (Fin (Fintype.card n))).sigma
        fun i => Finset.Ioi i,
        (f ((Fintype.equivFin n).symm p.2) - f ((Fintype.equivFin n).symm p.1)) := by
  have h : TFIM.Kry (Matrix.diagonal f) c =
      Matrix.diagonal c * (Matrix.vandermonde (f ∘ (Fintype.equivFin n).symm)).submatrix
        (Fintype.equivFin n) (Fintype.equivFin n) := by
    ext i j
    rw [TFIM.Kry_apply, Matrix.diagonal_pow, Matrix.mulVec_diagonal, Matrix.diagonal_mul]
    simp [Matrix.vandermonde_apply, mul_comm]
  rw [h, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_submatrix_equiv_self,
    Matrix.det_vandermonde, Finset.prod_sigma']
  rfl

/-- Conjugating by a unitary transforms the Krylov matrix by left multiplication. -/
theorem Kry_conj {n : Type*} [Fintype n] [DecidableEq n] (U D : Matrix n n ℂ)
    (hU : star U * U = 1) (v : n → ℂ) :
    TFIM.Kry (U * D * star U) v = U * TFIM.Kry D (star U *ᵥ v) := by
  have hpow : ∀ k : ℕ, (U * D * star U) ^ k * U = U * D ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, pow_succ', Matrix.mul_assoc (U * D), ← Matrix.mul_assoc
        (star U), hU, Matrix.one_mul, Matrix.mul_assoc]
  have hpow' : ∀ k : ℕ, (U * D * star U) ^ k = U * D ^ k * star U := by
    intro k
    have hU' : U * star U = 1 := mul_eq_one_comm.1 hU
    rw [← hpow k, Matrix.mul_assoc _ U (star U), hU', Matrix.mul_one]
  ext i j
  have h1 : (U * TFIM.Kry D (star U *ᵥ v)) i j =
      (U *ᵥ ((D ^ (Fintype.equivFin n j : ℕ)) *ᵥ (star U *ᵥ v))) i := rfl
  rw [h1, TFIM.Kry_apply, hpow', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- A product is bounded by one of its factors times a bound on the others. -/
theorem prod_le_pow_mul {ι : Type*} [DecidableEq ι] (S : Finset ι) (g : ι → ℝ) (B : ℝ)
    (hg0 : ∀ x ∈ S, 0 ≤ g x) (hgB : ∀ x ∈ S, g x ≤ B) {a : ι} (ha : a ∈ S) :
    ∏ x ∈ S, g x ≤ B ^ (S.card - 1) * g a := by
  rw [← Finset.mul_prod_erase S g ha, mul_comm, ← Finset.card_erase_of_mem ha]
  refine mul_le_mul_of_nonneg_right ?_ (hg0 a ha)
  calc ∏ x ∈ S.erase a, g x ≤ ∏ _x ∈ S.erase a, B :=
        Finset.prod_le_prod₀ (fun x hx => hg0 x (Finset.mem_of_mem_erase hx))
          (fun x hx => hgB x (Finset.mem_of_mem_erase hx))
    _ = B ^ (S.erase a).card := Finset.prod_const _

/-- Eigenvalues are bounded by the L2 operator norm. -/
theorem abs_eigenvalues_le_norm {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (k : n) : |hA.eigenvalues k| ≤ ‖A‖ := by
  have hv : ‖hA.eigenvectorBasis k‖ = 1 := hA.eigenvectorBasis.orthonormal.1 k
  have heq : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A (hA.eigenvectorBasis k) =
      (hA.eigenvalues k) • hA.eigenvectorBasis k := by
    apply (WithLp.ofLp_injective 2)
    rw [Matrix.ofLp_toEuclideanCLM]
    exact hA.mulVec_eigenvectorBasis k
  have h := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A).le_opNorm (hA.eigenvectorBasis k)
  rw [heq, norm_smul, hv, mul_one, mul_one, Real.norm_eq_abs, Matrix.l2_opNorm_toEuclideanCLM]
    at h
  exact h

/-- If two eigenvalues of a Hermitian matrix are close, its Krylov determinant with the
all-ones vector is small. -/
theorem norm_det_Kry_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : A.IsHermitian) (j k : n) (hjk : j ≠ k) :
    ‖(TFIM.Kry A (fun _ => (1 : ℂ))).det‖ ≤
      (Fintype.card n : ℝ) ^ Fintype.card n *
        (2 * ‖A‖) ^ (Fintype.card n * (Fintype.card n - 1) / 2 - 1) *
        |hA.eigenvalues j - hA.eigenvalues k| := by
  classical
  set e := Fintype.equivFin n with he
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hU : U ∈ Matrix.unitaryGroup n ℂ := hA.eigenvectorUnitary.2
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  set f : n → ℂ := RCLike.ofReal ∘ hA.eigenvalues with hf
  set c : n → ℂ := star U *ᵥ (fun _ => (1 : ℂ)) with hc
  have hsp : A = U * Matrix.diagonal f * star U := hA.spectral_theorem
  have hK : TFIM.Kry A (fun _ => (1 : ℂ)) = U * TFIM.Kry (Matrix.diagonal f) c :=
    (congrArg (fun M => TFIM.Kry M (fun _ => (1 : ℂ))) hsp).trans (Kry_conj U _ hUU _)
  have hnorm : ∀ x y, ‖f x - f y‖ = |hA.eigenvalues x - hA.eigenvalues y| := by
    intro x y
    simp only [hf, Function.comp_apply]
    rw [← RCLike.ofReal_sub, RCLike.norm_ofReal]
  have hdetU : ‖U.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hU)
  have hcs : ∀ s, ‖c s‖ ≤ (Fintype.card n : ℝ) := by
    intro s
    have h1 : c s = ∑ i, (star U) s i := by
      simp [hc, Matrix.mulVec, dotProduct]
    rw [h1]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖(star U) s i‖ ≤ ∑ _i : n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary (Unitary.star_mem hU) s i
      _ = Fintype.card n := by simp
  have hprodc : ∏ s, ‖c s‖ ≤ (Fintype.card n : ℝ) ^ Fintype.card n := by
    calc ∏ s, ‖c s‖ ≤ ∏ _s : n, (Fintype.card n : ℝ) :=
          Finset.prod_le_prod₀ (fun s _ => norm_nonneg _) (fun s _ => hcs s)
      _ = (Fintype.card n : ℝ) ^ Fintype.card n := by simp
  have h2A : ∀ x y, |hA.eigenvalues x - hA.eigenvalues y| ≤ 2 * ‖A‖ := by
    intro x y
    have hx := abs_eigenvalues_le_norm hA x
    have hy := abs_eigenvalues_le_norm hA y
    have := abs_sub (hA.eigenvalues x) (hA.eigenvalues y)
    linarith
  -- the distinguished pair
  have hne : e j ≠ e k := fun h => hjk (e.injective h)
  obtain ⟨p, hp, hpval⟩ : ∃ p ∈ (Finset.univ : Finset (Fin (Fintype.card n))).sigma
      (fun i => Finset.Ioi i), ‖f (e.symm p.2) - f (e.symm p.1)‖ =
        |hA.eigenvalues j - hA.eigenvalues k| := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨⟨e j, e k⟩, by simpa using h, ?_⟩
      rw [hnorm]
      simp [abs_sub_comm]
    · refine ⟨⟨e k, e j⟩, by simpa using h, ?_⟩
      rw [hnorm]
      simp
  have hprod := prod_le_pow_mul ((Finset.univ : Finset (Fin (Fintype.card n))).sigma
      (fun i => Finset.Ioi i)) (fun p => ‖f (e.symm p.2) - f (e.symm p.1)‖) (2 * ‖A‖)
      (fun _ _ => norm_nonneg _) (fun x _ => by rw [hnorm]; exact h2A _ _) hp
  rw [card_pairs, hpval] at hprod
  rw [hK, Matrix.det_mul, det_Kry_diagonal, norm_mul, norm_mul, hdetU, one_mul, norm_prod,
    norm_prod, mul_assoc]
  exact mul_le_mul hprodc hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)

/-- For a diagonal matrix with separated entries the Krylov determinant is large. -/
theorem le_norm_det_Kry_diagonal {n : Type*} [Fintype n] [DecidableEq n] (f : n → ℂ)
    (g : ℝ) (hg : 0 ≤ g) (hf : ∀ s t, s ≠ t → g ≤ ‖f s - f t‖) :
    g ^ (Fintype.card n * (Fintype.card n - 1) / 2) ≤
      ‖(TFIM.Kry (Matrix.diagonal f) (fun _ => (1 : ℂ))).det‖ := by
  rw [det_Kry_diagonal, Finset.prod_const_one, one_mul, norm_prod, ← card_pairs,
    ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => hg) fun p hp => hf _ _ ?_
  intro h
  have h' := (Fintype.equivFin n).symm.injective h
  have hlt : p.1 < p.2 := by simpa using hp
  exact (ne_of_gt hlt) h'

open Polynomial in
/-- The top coefficient of a product of polynomials with prescribed degree bounds. -/
theorem coeff_prod_of_natDegree_le' {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ)
    (a : ι → ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ a i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, a i) = ∏ i ∈ s, (f i).coeff (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.prod_insert hx,
      ← ih fun i hi => h i (Finset.mem_insert_of_mem hi)]
    refine coeff_mul_add_eq_of_natDegree_le (h x (Finset.mem_insert_self x s)) ?_
    exact (natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun i hi => h i (Finset.mem_insert_of_mem hi))

open Polynomial in
/-- If the entries of column `j` of a polynomial matrix have degree at most `a j`, with
coefficient matrix `T` at these degrees, then the determinant has degree at most `∑ j, a j`
with coefficient `det T`. -/
theorem det_coeff_of_natDegree_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (Polynomial ℂ)) (a : n → ℕ) (T : Matrix n n ℂ)
    (hdeg : ∀ i j, (M i j).natDegree ≤ a j) (hT : ∀ i j, (M i j).coeff (a j) = T i j) :
    M.det.natDegree ≤ ∑ j, a j ∧ M.det.coeff (∑ j, a j) = T.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_intCast, zero_add]
    exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => hdeg _ _)
  · rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [coeff_intCast_mul, coeff_prod_of_natDegree_le' _ _ _ fun i _ => hdeg _ _]
    simp only [hT]

open Polynomial in
/-- Degrees and top coefficients of the Krylov vectors of `A₀ + X • A₁`. -/
theorem mulVec_pow_natDegree {n : Type*} [Fintype n] [DecidableEq n]
    (A₀ A₁ : Matrix n n ℂ) (w : n → ℂ) (k : ℕ) (i : n) :
    ((((A₀.map C + (X : Polynomial ℂ) • A₁.map C) ^ k) *ᵥ (C ∘ w)) i).natDegree ≤ k ∧
      ((((A₀.map C + (X : Polynomial ℂ) • A₁.map C) ^ k) *ᵥ (C ∘ w)) i).coeff k =
        ((A₁ ^ k) *ᵥ w) i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have hi : (((A₀.map C + (X : Polynomial ℂ) • A₁.map C) ^ (k + 1)) *ᵥ (C ∘ w)) i =
        ∑ l, (C (A₀ i l) + X * C (A₁ i l)) *
          (((A₀.map C + (X : Polynomial ℂ) • A₁.map C) ^ k) *ᵥ (C ∘ w)) l := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      rfl
    have hr : ((A₁ ^ (k + 1)) *ᵥ w) i = ∑ l, A₁ i l * ((A₁ ^ k) *ᵥ w) l := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      rfl
    rw [hi, hr]
    constructor
    · refine natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
      have h1 : natDegree (C (A₀ i l) + X * C (A₁ i l)) ≤ 1 := by compute_degree
      have := natDegree_mul_le_of_le h1 (ih l).1
      omega
    · rw [finsetSum_coeff]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_X_mul, coeff_C_mul, (ih l).2,
        coeff_eq_zero_of_natDegree_lt (by have := (ih l).1; omega), mul_zero, zero_add]

open Polynomial in
/-- Along a line `A₀ + r • A₁` the Krylov determinant is a polynomial in `r` of degree
at most `d` whose coefficient of `r ^ d` is the Krylov determinant of `A₁`. -/
theorem exists_poly_det_Kry {n : Type*} [Fintype n] [DecidableEq n]
    (A₀ A₁ : Matrix n n ℂ) (w : n → ℂ) :
    ∃ p : Polynomial ℂ,
      p.natDegree ≤ Fintype.card n * (Fintype.card n - 1) / 2 ∧
      p.coeff (Fintype.card n * (Fintype.card n - 1) / 2) = (TFIM.Kry A₁ w).det ∧
      ∀ r : ℂ, p.eval r = (TFIM.Kry (A₀ + r • A₁) w).det := by
  have hsum : ∑ j : n, (Fintype.equivFin n j : ℕ) =
      Fintype.card n * (Fintype.card n - 1) / 2 := by
    rw [Equiv.sum_comp (Fintype.equivFin n) (fun i => (i : ℕ)),
      Fin.sum_univ_eq_sum_range (fun i => i) (Fintype.card n), Finset.sum_range_id]
  have key := det_coeff_of_natDegree_le
    (TFIM.Kry (A₀.map C + (X : Polynomial ℂ) • A₁.map C) (C ∘ w))
    (fun j => (Fintype.equivFin n j : ℕ)) (TFIM.Kry A₁ w)
    (fun i j => (mulVec_pow_natDegree A₀ A₁ w _ i).1)
    (fun i j => (mulVec_pow_natDegree A₀ A₁ w _ i).2)
  rw [hsum] at key
  refine ⟨_, key.1, key.2, fun r => ?_⟩
  have h := TFIM.map_det_Kry (Polynomial.evalRingHom r)
    (A₀.map C + (X : Polynomial ℂ) • A₁.map C) (C ∘ w)
  have hM : (A₀.map C + (X : Polynomial ℂ) • A₁.map C).map (Polynomial.evalRingHom r) =
      A₀ + r • A₁ := by
    ext i j
    simp
    exact mul_comm _ _
  have hvec : (Polynomial.evalRingHom r) ∘ (C ∘ w) = w := by
    funext i
    simp
  rw [hM, hvec] at h
  exact h

end WeakLink