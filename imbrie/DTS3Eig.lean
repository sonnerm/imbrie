import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# DTS3Eig · the diagonal of a unitary diagonalisation is a rearrangement of the spectrum

Helper for item S3 (`DTStep.gapInv_step`): two distinct diagonal entries of `U H U^*` (diagonal, `H`
Hermitian, `U` unitary) are the eigenvalues of `H` at two distinct indices.
-/

set_option autoImplicit false

open Matrix

namespace PX.DT

theorem diag_mem_eig {ι : Type*} [Fintype ι] [DecidableEq ι] {H U : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hU : star U * U = 1) (hd : (U * H * star U).IsDiag) :
    Multiset.map (fun i => (U * H * star U) i i) Finset.univ.val =
      Multiset.map (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) Finset.univ.val := by
  have hc : (U * H * star U).charpoly = H.charpoly := by
    rw [charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have h1 : (U * H * star U).charpoly.roots = H.charpoly.roots := by rw [hc]
  rw [hH.roots_charpoly_eq_eigenvalues, ← hd.diagonal_diag, charpoly_diagonal,
    Polynomial.roots_prod _ _ (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])] at h1
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at h1
  exact h1

theorem eig_pair {ι : Type*} [Fintype ι] [DecidableEq ι] {H U : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hU : star U * U = 1) (hd : (U * H * star U).IsDiag) {a a' : ι}
    (haa : a ≠ a') :
    ∃ b b', b ≠ b' ∧ ((hH.eigenvalues b : ℝ) : ℂ) = (U * H * star U) a a ∧
      ((hH.eigenvalues b' : ℝ) : ℂ) = (U * H * star U) a' a' := by
  have hm := diag_mem_eig hH hU hd
  set N := U * H * star U
  set f : ι → ℂ := fun i => N i i
  set g : ι → ℂ := fun i => ((hH.eigenvalues i : ℝ) : ℂ)
  have mem : ∀ i, ∃ b, g b = f i := by
    intro i
    have : f i ∈ Multiset.map f Finset.univ.val := Multiset.mem_map_of_mem _ (Finset.mem_univ _)
    rw [hm] at this
    obtain ⟨b, -, hb⟩ := Multiset.mem_map.mp this
    exact ⟨b, hb⟩
  by_cases he : f a = f a'
  · have hcnt := congrArg (Multiset.count (f a)) hm
    rw [Multiset.count_map, Multiset.count_map] at hcnt
    have h2 : 1 < (Finset.univ.filter fun i => f a = f i).card := by
      rw [Finset.one_lt_card]
      exact ⟨a, by simp, a', by simp [he], haa⟩
    have h3 : 1 < (Finset.univ.filter fun i => f a = g i).card := by
      have e1 : (Finset.univ.filter fun i => f a = f i).card =
          Multiset.card (Finset.univ.val.filter fun i => f a = f i) := rfl
      have e2 : (Finset.univ.filter fun i => f a = g i).card =
          Multiset.card (Finset.univ.val.filter fun i => f a = g i) := rfl
      rw [e2, ← hcnt, ← e1]
      exact h2
    obtain ⟨b, hb, b', hb', hne⟩ := Finset.one_lt_card.mp h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hb'
    exact ⟨b, b', hne, hb.symm, (hb'.symm.trans he : g b' = f a')⟩
  · obtain ⟨b, hb⟩ := mem a
    obtain ⟨b', hb'⟩ := mem a'
    refine ⟨b, b', fun e => he ?_, hb, hb'⟩
    rw [← hb, ← hb', e]

end PX.DT
