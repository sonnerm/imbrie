import imbrie.ext.anderson.Exact

/-! Action of the project's spin Hamiltonian on the occupation basis. -/
noncomputable section
open Matrix MBL Finset
namespace Anderson

theorem site_single_mulVec {L : ℕ} (i : Fin L) (a b : Fin 2)
    (ψ : Config L → ℂ) (s : Config L) :
    (siteOp i (Matrix.single a b 1) *ᵥ ψ) s =
      if s i = a then ψ (Function.update s i b) else 0 := by
  classical
  change (∑ t, siteOp i (Matrix.single a b 1) s t * ψ t) = _
  rw [Finset.sum_eq_single (Function.update s i b)]
  · have hoff : ∀ j, j ≠ i → s j = Function.update s i b j :=
      fun j hj => (Function.update_of_ne hj b s).symm
    simp only [siteOp, Matrix.of_apply, Function.update_self]
    rw [ite_eq_left hoff]
    by_cases hs : s i = a
    · simp [hs]
    · simp [hs, Matrix.single_apply_of_row_ne (Ne.symm hs)]
  · intro t _ ht
    by_cases hoff : ∀ j, j ≠ i → s j = t j
    · have hti : t i ≠ b := by
        intro h
        apply ht
        funext j
        by_cases hj : j = i
        · simpa [hj] using h
        · simp [hj, hoff j hj]
      simp [siteOp, Matrix.single, Ne.symm hti]
    · simp [siteOp, hoff]
  · simp

private theorem occupation_single : occupation = Matrix.single 1 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem lower_single : lower = Matrix.single 0 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem raise_single : star lower = Matrix.single 1 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower, Matrix.single]

theorem star_siteOp {L : ℕ} (i : Fin L) (a : Matrix (Fin 2) (Fin 2) ℂ) :
    star (siteOp i a) = siteOp i (star a) := by
  ext s t
  have hoff : (∀ j, j ≠ i → t j = s j) ↔ (∀ j, j ≠ i → s j = t j) := by
    constructor <;> intro h j hj <;> exact (h j hj).symm
  simp only [siteOp, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply, hoff]
  split_ifs <;> simp

/-- Either orientation of a hop exchanges the two occupations if they differ.
The computational configuration s supplies the row and the exchanged
configuration supplies the column of the hopping matrix. -/
theorem hop_mulVec {L : ℕ} {i j : Fin L} (hij : i ≠ j) (ψ : Config L → ℂ) (s : Config L) :
    let hop := siteOp i (star lower) * siteOp j lower
    ((hop + star hop) *ᵥ ψ) s = if s i = s j then 0 else ψ (s ∘ Equiv.swap i j) := by
  classical
  dsimp only
  simp only [Matrix.add_mulVec, Pi.add_apply, star_mul, star_siteOp, star_star,
    ← Matrix.mulVec_mulVec]
  rw [raise_single, lower_single]
  simp only [site_single_mulVec,
    Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij)]
  have sw : Function.update (Function.update s i (s j)) j (s i) = s ∘ Equiv.swap i j := by
    funext x
    by_cases hi : x = i
    · simp [hi, hij]
    by_cases hj : x = j
    · simp [hj]
    simp [Function.update_of_ne, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
  have sw' : Function.update (Function.update s j (s i)) i (s j) = s ∘ Equiv.swap i j := by
    rwa [Function.update_comm hij.symm]
  generalize hu : s i = u at *
  generalize hv : s j = v at *
  fin_cases u <;> fin_cases v <;> simp_all

/-- Full wavefunction action of the open-chain Hamiltonian. -/
theorem hamiltonian_mulVec {Ω : Type*} (V : ℕ → Ω → ℝ) (L : ℕ) (ω : Ω)
    (ψ : Config L → ℂ) (s : Config L) :
    (hamiltonian V L ω *ᵥ ψ) s = ∑ i : Fin L,
      ((if s i = 1 then (V i.val ω : ℂ) * ψ s else 0) +
       if h : i.val + 1 < L then
         let j : Fin L := ⟨i.val+1,h⟩
         if s i = s j then 0 else ψ (s ∘ Equiv.swap i j)
       else 0) := by
  classical
  simp only [hamiltonian, Matrix.sum_mulVec, Finset.sum_apply, Matrix.add_mulVec,
    Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, occupation_single,
    site_single_mulVec]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  · by_cases hi : s i = 1
    · have hu : Function.update s i 1 = s := hi ▸ Function.update_eq_self i s
      simp [hi, hu]
    · simp [hi]
  · by_cases h : i.val + 1 < L
    · simp only [h, dite_true]
      apply hop_mulVec
      intro hn
      have hh : i.val = i.val+1 := congrArg Fin.val hn
      omega
    · simp [h]

end Anderson
