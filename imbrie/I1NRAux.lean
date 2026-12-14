import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef

/-!
# I1NRAux: unitary invariance and partial evaluation by a density matrix

Abstract complex-matrix lemmas used by `I1ETr`, `I1EShell`, `I1ES3`, and `I1ES3Inst`:

* `norm_unitary_conj`: the operator norm is invariant under unitary conjugation.
* `isoV`, `pevVec`, `pev`, `IsDensity`: partial evaluation `pev ρ X = (id ⊗ ρ)(X) = Tr₂((1 ⊗ ρ) X)`
  and pure-vector evaluation `pevVec φ X = (1 ⊗ ⟨φ|) X (1 ⊗ |φ⟩)`.
* `norm_pevVec_le`, `pev_eq_sum`, `IsDensity.exists_frame`, `col_unit`, `norm_pev_le`, `pev_smul`,
  `norm_kronecker_one_le`: contraction, spectral decomposition, scalar homogeneity, and Kronecker
  extension by the identity.
-/

set_option autoImplicit false

namespace I1NRAux

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

section frame

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The operator norm does not see a unitary frame. -/
theorem norm_unitary_conj {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    ‖Uᴴ * X * U‖ = ‖X‖ := by
  rw [CStarRing.norm_mul_mem_unitary _ hU, ← star_eq_conjTranspose,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem_iff.2 hU)]

end frame

section pev

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- `1 ⊗ |φ⟩ : ℂ^m → ℂ^(m × n)`. -/
def isoV (m : Type*) [DecidableEq m] {n : Type*} (φ : n → ℂ) : Matrix (m × n) m ℂ :=
  Matrix.of fun p j => if p.1 = j then φ p.2 else 0

/-- Evaluation of the second factor in the vector state `φ`: `(1 ⊗ ⟨φ|) X (1 ⊗ |φ⟩)`. -/
def pevVec (φ : n → ℂ) (X : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ :=
  (isoV m φ)ᴴ * X * isoV m φ

/-- Partial evaluation by `ρ` on the second factor: `(id ⊗ ρ)(X) = Tr₂((1 ⊗ ρ) X)`. -/
def pev (ρ : Matrix n n ℂ) (X : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ :=
  Matrix.of fun i j => ∑ a, ∑ b, X (i, a) (j, b) * ρ b a

omit [DecidableEq n] in
lemma mul_isoV_apply {k : Type*} (φ : n → ℂ) (Y : Matrix k (m × n) ℂ) (c : k) (j : m) :
    (Y * isoV m φ) c j = ∑ b, Y c (j, b) * φ b := by
  simp only [Matrix.mul_apply, isoV, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp
  · intro x _ hx
    simp [hx]
  · intro h
    exact absurd (Finset.mem_univ j) h

omit [DecidableEq n] in
lemma isoV_conjTranspose_mul_apply {k : Type*} (φ : n → ℂ) (Y : Matrix (m × n) k ℂ) (i : m)
    (c : k) : ((isoV m φ)ᴴ * Y) i c = ∑ a, star (φ a) * Y (i, a) c := by
  simp only [Matrix.mul_apply, isoV, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp
  · intro x _ hx
    simp [hx]
  · intro h
    exact absurd (Finset.mem_univ i) h

omit [DecidableEq n] in
lemma pevVec_apply (φ : n → ℂ) (X : Matrix (m × n) (m × n) ℂ) (i j : m) :
    pevVec φ X i j = ∑ a, ∑ b, star (φ a) * X (i, a) (j, b) * φ b := by
  unfold pevVec
  rw [mul_isoV_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [isoV_conjTranspose_mul_apply, Finset.sum_mul]

omit [DecidableEq n] in
lemma isoV_conjTranspose_mul_self (φ : n → ℂ) :
    (isoV m φ)ᴴ * isoV m φ = (∑ a, star (φ a) * φ a) • (1 : Matrix m m ℂ) := by
  ext i j
  rw [isoV_conjTranspose_mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j
  · simp [isoV, h]
  · simp [isoV, h]

lemma norm_one_le : ‖(1 : Matrix m m ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp

omit [DecidableEq n] in
lemma norm_isoV_le_one {φ : n → ℂ} (hφ : ∑ a, star (φ a) * φ a = 1) :
    ‖isoV m φ‖ ≤ 1 := by
  have h : ‖isoV m φ‖ * ‖isoV m φ‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, isoV_conjTranspose_mul_self, hφ, one_smul]
    exact norm_one_le
  by_contra h1
  have h1' : 1 < ‖isoV m φ‖ := lt_of_not_ge h1
  exact not_lt_of_ge h (by simpa using mul_lt_mul'' h1' h1' zero_le_one zero_le_one)

/-- The evaluation in a unit vector state is a contraction. -/
theorem norm_pevVec_le {φ : n → ℂ} (hφ : ∑ a, star (φ a) * φ a = 1)
    (X : Matrix (m × n) (m × n) ℂ) : ‖pevVec φ X‖ ≤ ‖X‖ := by
  have hV := norm_isoV_le_one (m := m) hφ
  have hV' : ‖(isoV m φ)ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact hV
  unfold pevVec
  calc ‖(isoV m φ)ᴴ * X * isoV m φ‖ ≤ ‖(isoV m φ)ᴴ * X‖ * ‖isoV m φ‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(isoV m φ)ᴴ‖ * ‖X‖) * ‖isoV m φ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖X‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hV' (norm_nonneg _)) hV (norm_nonneg _)
          (mul_nonneg zero_le_one (norm_nonneg _))
    _ = ‖X‖ := by rw [one_mul, mul_one]

/-- **(2.2), the mixture.** If `ρ = U diag(w) Uᴴ`, the partial evaluation by `ρ` is the mixture,
with the weights `w`, of the evaluations in the columns of `U`. -/
theorem pev_eq_sum (U : Matrix n n ℂ) (w : n → ℂ) (X : Matrix (m × n) (m × n) ℂ) :
    pev (U * diagonal w * Uᴴ) X = ∑ c, w c • pevVec (fun a => U a c) X := by
  ext i j
  have hρ : ∀ b a, (U * diagonal w * Uᴴ) b a = ∑ c, U b c * w c * star (U a c) := by
    intro b a
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  rw [Matrix.sum_apply]
  simp only [pev, Matrix.of_apply, hρ, Matrix.smul_apply, pevVec_apply, smul_eq_mul,
    Finset.mul_sum]
  calc ∑ a, ∑ b, ∑ c, X (i, a) (j, b) * (U b c * w c * star (U a c))
      = ∑ a, ∑ c, ∑ b, X (i, a) (j, b) * (U b c * w c * star (U a c)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, X (i, a) (j, b) * (U b c * w c * star (U a c)) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        ring

/-- A density matrix: positive semidefinite of trace one. -/
def IsDensity (ρ : Matrix n n ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- Spectral form of a density matrix: a unitary frame and a probability vector. -/
theorem IsDensity.exists_frame {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) :
    ∃ U : Matrix n n ℂ, U ∈ unitaryGroup n ℂ ∧ ∃ w : n → ℝ, (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧
      ρ = U * diagonal (fun c => (w c : ℂ)) * Uᴴ := by
  have hH := hρ.1.isHermitian
  refine ⟨(hH.eigenvectorUnitary : Matrix n n ℂ), hH.eigenvectorUnitary.2, hH.eigenvalues,
    fun c => hρ.1.eigenvalues_nonneg c, ?_, ?_⟩
  · have h := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at h
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    exact h.symm
  · have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h

lemma col_unit {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (c : n) :
    ∑ a, star (U a c) * U a c = 1 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff'.1 hU) c) c
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simpa [Matrix.star_apply] using h

/-- **Item 2 (contraction).** The partial evaluation by a density matrix is a contraction in
operator norm. -/
theorem norm_pev_le {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) (X : Matrix (m × n) (m × n) ℂ) :
    ‖pev ρ X‖ ≤ ‖X‖ := by
  obtain ⟨U, hU, w, hw0, hw1, rfl⟩ := hρ.exists_frame
  rw [pev_eq_sum]
  calc ‖∑ c, (w c : ℂ) • pevVec (fun a => U a c) X‖
      ≤ ∑ c, ‖(w c : ℂ) • pevVec (fun a => U a c) X‖ := norm_sum_le _ _
    _ ≤ ∑ c, w c * ‖X‖ := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw0 c)]
        exact mul_le_mul_of_nonneg_left (norm_pevVec_le (col_unit hU c) X) (hw0 c)
    _ = ‖X‖ := by rw [← Finset.sum_mul, hw1, one_mul]

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
theorem pev_smul (ρ : Matrix n n ℂ) (c : ℂ) (X : Matrix (m × n) (m × n) ℂ) :
    pev ρ (c • X) = c • pev ρ X := by
  ext i j
  simp only [pev, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- `‖A ⊗ 1‖ ≤ ‖A‖`. -/
theorem norm_kronecker_one_le (A : Matrix m m ℂ) : ‖A ⊗ₖ (1 : Matrix n n ℂ)‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
  change ‖Matrix.toEuclideanLin (A ⊗ₖ (1 : Matrix n n ℂ)) x‖ ≤ ‖A‖ * ‖x‖
  have hent : ∀ (i : m) (b : n),
      (Matrix.toEuclideanLin (A ⊗ₖ (1 : Matrix n n ℂ)) x).ofLp (i, b) =
        (A *ᵥ fun j => x.ofLp (j, b)) i := by
    intro i b
    change ((A ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ x.ofLp) (i, b) = _
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hc
      simp [Ne.symm hc]
    · intro h
      exact absurd (Finset.mem_univ b) h
  have hsq : ‖Matrix.toEuclideanLin (A ⊗ₖ (1 : Matrix n n ℂ)) x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 fun j => x.ofLp (j, b))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq] at h2
    simp only [hent]
    exact h2
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp hsq

end pev

end I1NRAux
