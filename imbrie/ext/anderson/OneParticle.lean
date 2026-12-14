import imbrie.ext.anderson.OrbitalLabeling

/-! One-particle Anderson Hamiltonian, orthonormal eigenvectors, and spatial labels. -/

open Matrix Finset
noncomputable section
namespace Anderson

/-- Dirichlet restriction to the sites 0,...,L-1, with hopping amplitude one. -/
def oneParticle {L : ℕ} (v : Fin L → ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun i j => if i = j then v i else if Nat.dist i.val j.val = 1 then 1 else 0

theorem oneParticle_isHermitian {L : ℕ} (v : Fin L → ℝ) : (oneParticle v).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [oneParticle, Matrix.conjTranspose_apply]
  · simp [oneParticle, Matrix.conjTranspose_apply, hij, Ne.symm hij, Nat.dist_comm j.val i.val]

/-- The matrix with actual one-particle eigenvectors as columns. -/
def eigenbasis {L : ℕ} (v : Fin L → ℝ) : Matrix.unitaryGroup (Fin L) ℝ :=
  (oneParticle_isHermitian v).eigenvectorUnitary

/-- The weights of a real orthonormal basis have both margins equal to one. -/
def weightsOfBasis {L : ℕ} (w : Matrix.unitaryGroup (Fin L) ℝ) : OrbitalMass L where
  weight k x := (w.val x k)^2
  nonneg k x := sq_nonneg _
  row k := by
    have h := congrArg (fun a : Matrix (Fin L) (Fin L) ℝ => a k k) w.property.1
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, sq] using h
  col x := by
    have h := congrArg (fun a : Matrix (Fin L) (Fin L) ℝ => a x x) w.property.2
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, sq] using h

/-- Columns are eigenvectors indexed by spatial rank. -/
def labeledBasis {L : ℕ} (v : Fin L → ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  (eigenbasis v).val.submatrix id (weightsOfBasis (eigenbasis v)).labeling

theorem labeledBasis_mulVec {L : ℕ} (v : Fin L → ℝ) (i : Fin L) :
    oneParticle v *ᵥ (labeledBasis v).col i =
      (oneParticle_isHermitian v).eigenvalues ((weightsOfBasis (eigenbasis v)).labeling i) •
        (labeledBasis v).col i := by
  exact (oneParticle_isHermitian v).mulVec_eigenvectorBasis _

theorem labeledBasis_orthogonal {L : ℕ} (v : Fin L → ℝ) :
    labeledBasis v ∈ Matrix.unitaryGroup (Fin L) ℝ := by
  let w := eigenbasis v
  let e := (weightsOfBasis w).labeling
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  change (star (labeledBasis v) * labeledBasis v) i j = _
  have h := congrArg (fun a : Matrix (Fin L) (Fin L) ℝ => a (e i) (e j)) w.property.1
  change (star w.val * w.val) (e i) (e j) = _ at h
  simpa [labeledBasis, w, e, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.one_apply] using h

/-- At the open end an eigenvector's first value determines the entire vector.
The step at site j uses the equation on the preceding site. -/
theorem eigenvector_zero_of_first_zero {L : ℕ} [NeZero L] (v : Fin L → ℝ)
    {u : Fin L → ℝ} {energy : ℝ} (h : oneParticle v *ᵥ u = energy • u) (h₀ : u 0 = 0) : u = 0 := by
  have hall (n : ℕ) : ∀ j : Fin L, j.val = n → u j = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro j hj
      by_cases hz : n = 0
      · have : j = 0 := Fin.ext (hj.trans hz)
        simpa [this] using h₀
      let k : Fin L := ⟨n-1, by have := j.isLt; omega⟩
      have hk : k.val < n := by dsimp [k]; omega
      have hk0 := ih k.val hk k rfl
      have hkj : k ≠ j := by intro he; have := congrArg Fin.val he; omega
      have hadj : Nat.dist k.val j.val = 1 := by
        rw [Nat.dist_eq_sub_of_le (by omega)]
        dsimp [k]
        omega
      have hrow := congrFun h k
      change (∑ x, oneParticle v k x * u x) = energy * u k at hrow
      rw [Finset.sum_eq_single j, hk0, mul_zero] at hrow
      · simpa [oneParticle, hkj, hadj] using hrow
      · intro x _ hx
        by_cases hxlt : x.val < n
        · rw [ih x.val hxlt x rfl, mul_zero]
        · have hjx : x.val ≠ j.val := fun he => hx (Fin.ext he)
          have hkx : k ≠ x := by intro he; have := congrArg Fin.val he; omega
          have hdist : Nat.dist k.val x.val ≠ 1 := by
            rw [Nat.dist_eq_sub_of_le (by omega)]
            dsimp [k]
            omega
          simp [oneParticle, hkx, hdist]
      · simp
  exact funext fun j => hall _ j rfl

/-- The normalized real eigenvectors have nonzero amplitude at the open end. -/
theorem eigenbasis_first_ne_zero {L : ℕ} [NeZero L] (v : Fin L → ℝ) (j : Fin L) :
    (eigenbasis v).val 0 j ≠ 0 := by
  intro h
  have he := (oneParticle_isHermitian v).mulVec_eigenvectorBasis j
  have hu := eigenvector_zero_of_first_zero v he h
  have hn := (weightsOfBasis (eigenbasis v)).row j
  change (∑ x, ((eigenbasis v).val x j)^2) = 1 at hn
  have hall (x : Fin L) : (eigenbasis v).val x j = 0 := congrFun hu x
  simp [hall] at hn

/-- All finite-volume eigenvalues are distinct, for every potential. -/
theorem oneParticle_eigenvalues_injective {L : ℕ} (v : Fin L → ℝ) :
    Function.Injective (oneParticle_isHermitian v).eigenvalues := by
  intro i j hij
  let : NeZero L := ⟨by have := i.isLt; omega⟩
  let w := (eigenbasis v).val
  let f := w.col i
  let g := w.col j
  let lam := (oneParticle_isHermitian v).eigenvalues j
  have hf : oneParticle v *ᵥ f = lam • f := by
    rw [← show (oneParticle_isHermitian v).eigenvalues i = lam from hij]
    exact (oneParticle_isHermitian v).mulVec_eigenvectorBasis i
  have hg : oneParticle v *ᵥ g = lam • g := (oneParticle_isHermitian v).mulVec_eigenvectorBasis j
  have hsub : oneParticle v *ᵥ (g 0 • f - f 0 • g) = lam • (g 0 • f - f 0 • g) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hf, hg, smul_sub]
    simp only [smul_smul, mul_comm lam]
  have hzero := eigenvector_zero_of_first_zero v hsub (by simp [mul_comm])
  by_contra hne
  have horth : (∑ x, f x * g x) = 0 := by
    have h := congrArg (fun a : Matrix (Fin L) (Fin L) ℝ => a i j) (eigenbasis v).property.1
    simpa [f, g, w, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, hne] using h
  have hnorm : (∑ x, f x * f x) = 1 := by
    simpa [f, w, weightsOfBasis, sq] using (weightsOfBasis (eigenbasis v)).row i
  have hz (x : Fin L) : g 0 * (f x * f x) - f 0 * (f x * g x) = 0 := by
    have h := congrFun hzero x
    change g 0 * f x - f 0 * g x = 0 at h
    linear_combination f x * h
  have hsum : (∑ x, (g 0 * (f x * f x) - f 0 * (f x * g x))) = 0 := by simp [hz]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hnorm, horth] at hsum
  have hg0 : g 0 = 0 := by simpa only [mul_one, mul_zero, sub_zero] using hsum
  exact eigenbasis_first_ne_zero v j hg0

end Anderson
