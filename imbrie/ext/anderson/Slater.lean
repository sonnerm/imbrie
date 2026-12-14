import imbrie.ext.anderson.Fock

/-! The Schrödinger equation on antisymmetric coordinate wavefunctions. -/
noncomputable section
open Finset Matrix
namespace Anderson

/-- In coordinate order the row index enumerates orbitals and the column
index enumerates particles. Transposition preserves the Slater determinant. -/
def slater {L n : ℕ} (w : Matrix (Fin L) (Fin L) ℝ) (m s : Fin n → Fin L) : ℝ :=
  (Matrix.of fun a b => w (s b) (m a)).det

theorem sectorBasis_apply {L n : ℕ} (v : Fin L → ℝ) (s m : Set.powersetCard (Fin L) n) :
    (sectorBasis v n).val s m = slater (labeledBasis v)
      (Set.powersetCard.ofFinEmbEquiv.symm m) (Set.powersetCard.ofFinEmbEquiv.symm s) := by
  simp only [sectorBasis, Module.Basis.toMatrix_apply, OrthonormalBasis.toBasis_exteriorPower,
    exteriorPower.basis_apply, exteriorPower.basis_repr_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMultiDual_apply_ιMulti]
  simp only [Function.comp_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.reindex_apply,
    Equiv.symm_symm, Module.Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  rfl

private theorem product_eigenfunction {L n : ℕ} (h : Matrix (Fin L) (Fin L) ℝ)
    (f : Fin n → Fin L → ℝ) (e : Fin n → ℝ) (hf : ∀ k, h *ᵥ f k = e k • f k)
    (s : Fin n → Fin L) (k : Fin n) :
    (∑ y, h (s k) y * ∏ j, f j (Function.update s k y j)) =
    e k * ∏ j, f j (s j) := by
  let other := ∏ j ∈ univ.erase k, f j (s j)
  have split (y : Fin L) :
      (∏ j, f j (Function.update s k y j)) = f k y * other := by
    rw [← Finset.mul_prod_erase univ (fun j => f j (Function.update s k y j)) (mem_univ k)]
    rw [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have he := congrFun (hf k) (s k)
  change (∑ y, h (s k) y * f k y) = e k * f k (s k) at he
  simp only [split, ← mul_assoc, ← Finset.sum_mul, he]
  rw [mul_assoc]
  congr 1
  exact Finset.mul_prod_erase univ (fun j => f j (s j)) (mem_univ k)

/-- The sum of the one-particle operators on a Slater determinant has
eigenvalue equal to the sum of its orbital energies. Includes the vacuum. -/
theorem slater_eigenfunction {L n : ℕ} (h w : Matrix (Fin L) (Fin L) ℝ)
    (e : Fin L → ℝ) (hw : ∀ i, h *ᵥ w.col i = e i • w.col i)
    (m s : Fin n → Fin L) :
    (∑ k, ∑ y, h (s k) y * slater w m (Function.update s k y)) =
      (∑ k, e (m k)) * slater w m s := by
  simp only [slater, Matrix.det_apply', Matrix.of_apply, Finset.mul_sum]
  -- Sum the signed tensor products separately.
  simp_rw [Finset.sum_comm (s := (univ : Finset (Fin L))) (t := (univ : Finset (Equiv.Perm (Fin n))))]
  rw [Finset.sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Equiv.Perm (Fin n))))]
  apply Finset.sum_congr rfl
  intro σ _
  let f (j : Fin n) := w.col (m (σ j))
  let sign : ℝ := (Equiv.Perm.sign σ : ℤ)
  change (∑ k, ∑ y, h (s k) y * (sign * ∏ j, f j (Function.update s k y j))) =
    (∑ k, e (m k)) * (sign * ∏ j, f j (s j))
  have pull (k : Fin n) (y : Fin L) :
      h (s k) y * (sign * ∏ j, f j (Function.update s k y j)) =
      sign * (h (s k) y * ∏ j, f j (Function.update s k y j)) := by ring
  simp_rw [pull, ← Finset.mul_sum, product_eigenfunction h f (fun j => e (m (σ j)))
    (fun j => hw (m (σ j))) s]
  rw [← Finset.sum_mul, Equiv.sum_comp σ (fun i => e (m i))]
  ring

end Anderson
