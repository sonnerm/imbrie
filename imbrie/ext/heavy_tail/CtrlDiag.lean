import Mathlib

namespace HeavyTail

/-- A Hermitian matrix that is block diagonal with respect to a labelling `f` of the index
set has a diagonalizing unitary that is block diagonal with respect to the same labelling. -/
theorem exists_ctrl_diag_fibers {q κ : Type*} [Fintype q] [DecidableEq q] [Fintype κ] [DecidableEq κ]
    (H : Matrix q q ℂ) (hH : H.IsHermitian) (f : q → κ)
    (hf : ∀ s t, f s ≠ f t → H s t = 0) :
    ∃ U : Matrix.unitaryGroup q ℂ,
      (U : Matrix q q ℂ) * H * star (U : Matrix q q ℂ) =
        Matrix.diagonal (fun s => ((hH.submatrix (Subtype.val : {t // f t = f s} → q)).eigenvalues ⟨s,rfl⟩ : ℂ)) ∧
      ∀ s t, f s ≠ f t → (U : Matrix q q ℂ) s t = 0 := by
  classical
  let e : (Σ y, {x // f x = y}) ≃ q := Equiv.sigmaFiberEquiv f
  let Hv : ∀ v : κ, Matrix {s // f s = v} {s // f s = v} ℂ := fun v =>
    H.submatrix Subtype.val Subtype.val
  have hHv : ∀ v, (Hv v).IsHermitian := fun v => hH.submatrix _
  let W : ∀ v : κ, Matrix.unitaryGroup {s // f s = v} ℂ := fun v =>
    star (hHv v).eigenvectorUnitary
  let dv : ∀ v : κ, {s // f s = v} → ℂ := fun v => RCLike.ofReal ∘ (hHv v).eigenvalues
  have hW : ∀ v, (W v : Matrix {s // f s = v} {s // f s = v} ℂ) * Hv v * star (W v : Matrix {s // f s = v} {s // f s = v} ℂ)
      = Matrix.diagonal (dv v) := by
    intro v
    have hd := (hHv v).conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hd
    simpa only [W, dv, Unitary.coe_star, star_star] using hd
  have hWu : ∀ v, star (W v : Matrix {s // f s = v} {s // f s = v} ℂ) * (W v : Matrix {s // f s = v} {s // f s = v} ℂ) = 1 := fun v =>
    Unitary.coe_star_mul_self (W v)
  let B : Matrix (Σ y, {x // f x = y}) (Σ y, {x // f x = y}) ℂ :=
    Matrix.blockDiagonal' (fun v => (W v : Matrix {s // f s = v} {s // f s = v} ℂ))
  have hB : B = Matrix.blockDiagonal'
      (fun v => (W v : Matrix {s // f s = v} {s // f s = v} ℂ)) := rfl
  have hBc : B.conjTranspose = Matrix.blockDiagonal'
      (fun v => (W v : Matrix {s // f s = v} {s // f s = v} ℂ).conjTranspose) :=
    Matrix.blockDiagonal'_conjTranspose _
  have hBH : H.submatrix e e = Matrix.blockDiagonal' Hv := by
    ext ⟨v, s⟩ ⟨w, t⟩
    by_cases h : v = w
    · subst h
      rw [Matrix.blockDiagonal'_apply_eq]
      rfl
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
      apply hf
      rw [show f (e ⟨v, s⟩) = v from s.2, show f (e ⟨w, t⟩) = w from t.2]
      exact h
  have hH' : H = (Matrix.blockDiagonal' Hv).submatrix e.symm e.symm := by
    rw [← hBH]
    ext s t
    simp
  have hUU : star (B.submatrix e.symm e.symm) * B.submatrix e.symm e.symm = 1 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, hBc, hB, ← Matrix.blockDiagonal'_mul]
    have : (fun v => (W v : Matrix {s // f s = v} {s // f s = v} ℂ).conjTranspose * (W v : Matrix {s // f s = v} {s // f s = v} ℂ))
        = fun v => (1 : Matrix {s // f s = v} {s // f s = v} ℂ) := by
      funext v
      exact hWu v
    rw [this]
    exact (congrArg (fun M => Matrix.submatrix M e.symm e.symm)
      Matrix.blockDiagonal'_one).trans (Matrix.submatrix_one_equiv e.symm)
  refine ⟨⟨B.submatrix e.symm e.symm, Matrix.mem_unitaryGroup_iff'.mpr hUU⟩,
    ?_, ?_⟩
  · change B.submatrix e.symm e.symm * H * star (B.submatrix e.symm e.symm) = Matrix.diagonal (fun s => dv (f s) ⟨s,rfl⟩)
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix]
    conv_lhs => rw [hH']
    rw [
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      hBc, hB, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    have : (fun v => (W v : Matrix {s // f s = v} {s // f s = v} ℂ) * Hv v * (W v : Matrix {s // f s = v} {s // f s = v} ℂ).conjTranspose)
        = fun v => Matrix.diagonal (dv v) := by
      funext v
      exact hW v
    rw [this, Matrix.blockDiagonal'_diagonal]
    ext s t
    by_cases h : s = t
    · subst h
      simp [e, Equiv.sigmaFiberEquiv]
    · have h' : e.symm s ≠ e.symm t := fun hh => h (e.symm.injective hh)
      simp [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h']
  · intro s t hst
    change B (e.symm s) (e.symm t) = 0
    exact Matrix.blockDiagonal'_apply_ne _ _ _ hst
/-- Forget the canonical order within each fiber. -/
theorem exists_ctrl_diag {q κ : Type*} [Fintype q] [DecidableEq q] [Fintype κ] [DecidableEq κ]
    (H : Matrix q q ℂ) (hH : H.IsHermitian) (f : q → κ)
    (hf : ∀ s t, f s ≠ f t → H s t = 0) :
    ∃ U : Matrix.unitaryGroup q ℂ,
      (∃ d : q → ℂ, (U : Matrix q q ℂ) * H * star (U : Matrix q q ℂ) = Matrix.diagonal d) ∧
      ∀ s t, f s ≠ f t → (U : Matrix q q ℂ) s t = 0 := by
  obtain ⟨U,h,hw⟩ := exists_ctrl_diag_fibers H hH f hf
  exact ⟨U,⟨_,h⟩,hw⟩

end HeavyTail
