import imbrie.ext.anderson.OneParticle
import imbrie.ext.anderson.Exact

/-! The Anderson change of basis on the full computational spin space. -/

noncomputable section
open Matrix Finset MBL
namespace Anderson

/-- A spin configuration is determined by its occupied sites. -/
def occupiedSites (L : ℕ) : Config L ≃ Finset (Fin L) where
  toFun s := univ.filter (fun i => s i = 1)
  invFun t i := if i ∈ t then 1 else 0
  left_inv s := by
    funext i
    simp only [mem_filter, mem_univ, true_and]
    generalize s i = y
    fin_cases y <;> rfl
  right_inv t := by ext i; simp

/-- Fock-space basis indexed by particle number and the occupied subset. -/
abbrev Sectors (L : ℕ) := (n : Fin (L+1)) × Set.powersetCard (Fin L) n.val

def sectorIndex (L : ℕ) : Config L ≃ Sectors L := (occupiedSites L).trans {
  toFun := fun t => ⟨⟨t.card, Nat.lt_succ_of_le (by simpa using t.card_le_univ)⟩, ⟨t, rfl⟩⟩
  invFun := fun t => t.2.val
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨⟨n, hn⟩, ⟨t, ht⟩⟩
    change t.card = n at ht
    subst n
    rfl
}

/-- Wedge products of the spatially ordered Anderson eigenvectors in sector n. -/
def sectorBasis {L : ℕ} (v : Fin L → ℝ) (n : ℕ) :
    Matrix.unitaryGroup (Set.powersetCard (Fin L) n) ℝ :=
  let b := (EuclideanSpace.basisFun (Fin L) ℝ).exteriorPower n
  let e := (weightsOfBasis (eigenbasis v)).labeling
  let c := ((oneParticle_isHermitian v).eigenvectorBasis.reindex e.symm).exteriorPower n
  ⟨b.toBasis.toMatrix c.toBasis, b.toMatrix_orthonormalBasis_mem_unitary c⟩

private def sectorBlocks {L : ℕ} (v : Fin L → ℝ) : Matrix.unitaryGroup (Sectors L) ℝ := by
  let a (n : Fin (L+1)) := (sectorBasis v n.val).val
  refine ⟨Matrix.blockDiagonal' a, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  simp only [Matrix.star_eq_conjTranspose, Matrix.blockDiagonal'_conjTranspose,
    ← Matrix.blockDiagonal'_mul]
  have h (n : Fin (L+1)) : (a n)ᴴ * a n = 1 := (sectorBasis v n.val).property.1
  simp only [h]
  exact Matrix.blockDiagonal'_one

/-- Real orthogonal matrices act unitarily on complex spin amplitudes. -/
private def complexify {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : Matrix.unitaryGroup ι ℝ) : Matrix.unitaryGroup ι ℂ := by
  let f : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix
  refine ⟨f w.val, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  have hstar : star (f w.val) = f (star w.val) := by
    ext i j
    simp [f, Matrix.star_eq_conjTranspose]
  rw [hstar, ← map_mul, w.property.1, map_one]

/-- The candidate U in the project's convention is the adjoint of the
exterior-power basis transformation, in computational configuration order. -/
def dressing {L : ℕ} (v : Fin L → ℝ) : Matrix.unitaryGroup (Config L) ℂ :=
  let w := complexify (sectorBlocks v)
  let e := sectorIndex L
  star (⟨w.val.submatrix e e, Matrix.submatrix_equiv_mem_unitary.mpr w.property⟩ :
    Matrix.unitaryGroup (Config L) ℂ)

/-- Entries of the adjoint dressing in the computational basis. -/
theorem dressing_adjoint_apply {L : ℕ} (v : Fin L → ℝ) (s t : Config L) :
    (star (dressing v : Op L)) s t =
      ((Matrix.blockDiagonal' (fun n : Fin (L+1) => (sectorBasis v n.val).val)
        (sectorIndex L s) (sectorIndex L t) : ℝ) : ℂ) := by
  simp [dressing, complexify, sectorBlocks]

end Anderson
