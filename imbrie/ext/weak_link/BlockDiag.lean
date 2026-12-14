import imbrie.ext.weak_link.Tensor
import imbrie.ext.weak_link.Blocks

/-!
Diagonalization of the decoupled chain: the tensor product of the eigenvector unitaries of
the blocks diagonalizes the sum of the block Hamiltonians, with diagonal `blockEnergy`.
-/

open MBL Matrix

noncomputable section

namespace WeakLink

/-- The eigenvector unitary of an interval Hamiltonian, as a matrix. -/
private def blockEigvec (ω : Disorder) (o m : ℕ) : Op m :=
  ((intervalHam_isHermitian ω o m).eigenvectorUnitary : Matrix (Config m) (Config m) ℂ)

private theorem blockEigvec_mul_star (ω : Disorder) (o m : ℕ) :
    blockEigvec ω o m * star (blockEigvec ω o m) = 1 :=
  Unitary.coe_mul_star_self _

private theorem star_blockEigvec_mul (ω : Disorder) (o m : ℕ) :
    star (blockEigvec ω o m) * blockEigvec ω o m = 1 :=
  Unitary.coe_star_mul_self _

private theorem star_blockEigvec_conj (ω : Disorder) (o m : ℕ) :
    star (blockEigvec ω o m) * intervalHam ω o m * blockEigvec ω o m =
      Matrix.diagonal (fun s => ((intervalEig ω o m s : ℝ) : ℂ)) := by
  have h := (intervalHam_isHermitian ω o m).conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at h
  exact h

/-- The tensor product of the block diagonalizers diagonalizes the decoupled chain, with
diagonal `blockEnergy`, and it dresses a single-site operator into an operator that
commutes with every single-site operator of the other blocks. -/
theorem exists_block_diagonalizer {L : ℕ} (c : Composition L) (ω : Disorder) :
    ∃ U₀ : Matrix.unitaryGroup (Config L) ℂ,
      (U₀ : Op L) *
          (∑ i : Fin c.length,
            blockOp c i (intervalHam ω (c.sizeUpTo i) (c.blocksFun i))) *
          star (U₀ : Op L) =
        Matrix.diagonal (fun s => ((blockEnergy c ω s : ℝ) : ℂ)) ∧
      ∀ (x y : Fin L) (P Q : Matrix (Fin 2) (Fin 2) ℂ), c.index x ≠ c.index y →
        Commute (star (U₀ : Op L) * siteOp x P * (U₀ : Op L)) (siteOp y Q) := by
  set E : ∀ i : Fin c.length, Op (c.blocksFun i) :=
    fun i => blockEigvec ω (c.sizeUpTo i) (c.blocksFun i) with hE
  set u : ∀ i : Fin c.length, Op (c.blocksFun i) := fun i => star (E i) with hu
  have hu1 : ∀ i, u i * star (u i) = 1 := fun i => by
    simp only [hu, hE, star_star]
    exact star_blockEigvec_mul _ _ _
  have hE1 : ∀ i, E i * star (E i) = 1 := fun i => blockEigvec_mul_star _ _ _
  have hstar : star (tensor c u) = tensor c E := by
    rw [star_tensor]
    congr 1
    funext i
    exact star_star (E i)
  have hmem : tensor c u ∈ Matrix.unitaryGroup (Config L) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_tensor, tensor_mul]
    simp only [hu1]
    exact tensor_one c
  refine ⟨⟨tensor c u, hmem⟩, ?_, ?_⟩
  · change tensor c u * _ * star (tensor c u) = _
    rw [Finset.mul_sum, Finset.sum_mul]
    have hterm : ∀ i : Fin c.length,
        tensor c u * blockOp c i (intervalHam ω (c.sizeUpTo i) (c.blocksFun i)) *
            star (tensor c u) =
          Matrix.diagonal (fun s =>
            ((intervalEig ω (c.sizeUpTo i) (c.blocksFun i) (blockRes c i s) : ℝ) : ℂ)) := by
      intro i
      rw [tensor_conj_blockOp c u hu1 i]
      have h : u i * intervalHam ω (c.sizeUpTo i) (c.blocksFun i) * star (u i) =
          Matrix.diagonal (fun s =>
            ((intervalEig ω (c.sizeUpTo i) (c.blocksFun i) s : ℝ) : ℂ)) := by
        simp only [hu, hE, star_star]
        exact star_blockEigvec_conj _ _ _
      rw [h, blockOp_diagonal]
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    ext s t
    rw [Matrix.sum_apply]
    by_cases hst : s = t
    · subst hst
      simp only [Matrix.diagonal_apply_eq, blockEnergy, Complex.ofReal_sum]
    · simp only [Matrix.diagonal_apply_ne _ hst, Finset.sum_const_zero]
  · intro x y P Q hxy
    obtain ⟨i, k, rfl⟩ := exists_embedding_eq c x
    obtain ⟨j, k', rfl⟩ := exists_embedding_eq c y
    rw [c.index_embedding, c.index_embedding] at hxy
    change Commute (star (tensor c u) * siteOp (c.embedding i k) P * tensor c u) _
    have h2 : tensor c u = star (tensor c E) := by rw [← hstar, star_star]
    rw [hstar, h2, ← blockOp_siteOp, ← blockOp_siteOp, tensor_conj_blockOp c E hE1 i]
    exact blockOp_commute c hxy _ _
end WeakLink
