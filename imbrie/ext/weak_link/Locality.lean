import imbrie.ext.common.Twirl
import imbrie.ext.anderson.Majorana

/-!
# Locality of dressed Pauli operators under perturbation of the dressing unitary

* `WeakLink.tail_le_two`: the tail of a dressed Pauli operator is at most `2`.
* `WeakLink.opNorm_lbit_sub_localize_le`: if `U` is close to a unitary `U₀` whose dressed
  Pauli at `x` commutes with all single-site operators outside `S`, then the dressed Pauli
  of `U` at `x` is within `4 ‖U - U₀‖` of its localization on `S`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace WeakLink

open MBL

/-- Localization is a contraction in operator norm. -/
theorem norm_localize_le {L : ℕ} (S : Finset (Fin L)) (A : Op L) : ‖localize S A‖ ≤ ‖A‖ := by
  have h := Anderson.norm_localize_compl_le Sᶜ A
  rwa [compl_compl] at h

/-- `‖A - localize S A‖ ≤ 2 ‖A‖`. -/
theorem norm_sub_localize_le {L : ℕ} (S : Finset (Fin L)) (A : Op L) :
    ‖A - localize S A‖ ≤ 2 * ‖A‖ := by
  have h1 := norm_sub_le A (localize S A)
  have h2 := norm_localize_le S A
  linarith

/-- A unitary matrix has operator norm at most one. -/
theorem norm_unitary_le_one {L : ℕ} (U : Matrix.unitaryGroup (Config L) ℂ) :
    ‖(U : Op L)‖ ≤ 1 :=
  MFI.norm_le_one_of_star_mul_self _ (Unitary.coe_star_mul_self U)

/-- A dressed Pauli operator has operator norm at most one. -/
theorem norm_lbit_le_one {L : ℕ} (U : Matrix.unitaryGroup (Config L) ℂ) (x : Fin L)
    (a : Fin 3) : ‖lbit U x a‖ ≤ 1 := by
  have hU := norm_unitary_le_one U
  have hU' : ‖star (U : Op L)‖ ≤ 1 := by rw [norm_star]; exact hU
  have hσ := Anderson.norm_siteOp_pauli_le x a
  have h0 := norm_nonneg (U : Op L)
  have h0' := norm_nonneg (star (U : Op L))
  have h0σ := norm_nonneg (siteOp x (pauli a))
  have h1 : ‖star (U : Op L) * siteOp x (pauli a)‖ ≤ 1 := by
    have := norm_mul_le (star (U : Op L)) (siteOp x (pauli a))
    nlinarith
  have h2 := norm_mul_le (star (U : Op L) * siteOp x (pauli a)) (U : Op L)
  have h3 := norm_nonneg (star (U : Op L) * siteOp x (pauli a))
  unfold lbit
  nlinarith

/-- The tail of a dressed Pauli operator is at most 2. -/
theorem tail_le_two {L : ℕ} (U : Matrix.unitaryGroup (Config L) ℂ) (x : Fin L) (a : Fin 3)
    (r : ℕ) : tail U x a r ≤ 2 := by
  unfold tail
  rw [MFI.opNorm_eq]
  have h1 := norm_sub_localize_le (ball x r) (lbit U x a)
  have h2 := norm_lbit_le_one U x a
  linarith

theorem norm_lbit_sub_le {L : ℕ} (U U₀ : Matrix.unitaryGroup (Config L) ℂ)
    (x : Fin L) (a : Fin 3) :
    ‖lbit U x a - lbit U₀ x a‖ ≤ 2 * ‖(U : Op L) - (U₀ : Op L)‖ := by
  have e : lbit U x a - lbit U₀ x a =
      star (U : Op L) * siteOp x (pauli a) * ((U : Op L) - (U₀ : Op L)) +
        star ((U : Op L) - (U₀ : Op L)) * siteOp x (pauli a) * (U₀ : Op L) := by
    unfold lbit
    rw [star_sub]
    noncomm_ring
  have hU := norm_unitary_le_one U
  have hU' : ‖star (U : Op L)‖ ≤ 1 := by rw [norm_star]; exact hU
  have hU₀ := norm_unitary_le_one U₀
  have hσ := Anderson.norm_siteOp_pauli_le x a
  have hd := norm_nonneg ((U : Op L) - (U₀ : Op L))
  have t1 : ‖star (U : Op L) * siteOp x (pauli a) * ((U : Op L) - (U₀ : Op L))‖ ≤
      ‖(U : Op L) - (U₀ : Op L)‖ := by
    have a1 := norm_mul_le (star (U : Op L)) (siteOp x (pauli a))
    have a2 := norm_mul_le (star (U : Op L) * siteOp x (pauli a))
      ((U : Op L) - (U₀ : Op L))
    have a3 : ‖star (U : Op L) * siteOp x (pauli a)‖ ≤ 1 := by
      have := norm_nonneg (star (U : Op L))
      have := norm_nonneg (siteOp x (pauli a))
      nlinarith
    nlinarith
  have t2 : ‖star ((U : Op L) - (U₀ : Op L)) * siteOp x (pauli a) * (U₀ : Op L)‖ ≤
      ‖(U : Op L) - (U₀ : Op L)‖ := by
    have a1 := norm_mul_le (star ((U : Op L) - (U₀ : Op L))) (siteOp x (pauli a))
    rw [norm_star] at a1
    have a2 := norm_mul_le (star ((U : Op L) - (U₀ : Op L)) * siteOp x (pauli a))
      (U₀ : Op L)
    have a3 : ‖star ((U : Op L) - (U₀ : Op L)) * siteOp x (pauli a)‖ ≤
        ‖(U : Op L) - (U₀ : Op L)‖ := by
      have := norm_nonneg (siteOp x (pauli a))
      nlinarith
    have a4 := norm_nonneg (star ((U : Op L) - (U₀ : Op L)) * siteOp x (pauli a))
    have a5 := norm_nonneg (U₀ : Op L)
    nlinarith
  rw [e]
  exact (norm_add_le _ _).trans (by linarith)

/-- Changing the dressing unitary by `η` increases any one dressed-Pauli tail by at most `4η`. -/
theorem tail_le_tail_add {L : ℕ} (U U₀ : Matrix.unitaryGroup (Config L) ℂ)
    (x : Fin L) (a : Fin 3) (r : ℕ) :
    tail U x a r ≤ tail U₀ x a r + 4 * ‖(U : Op L) - (U₀ : Op L)‖ := by
  let A := lbit U x a
  let B := lbit U₀ x a
  let S := ball x r
  have he : A - localize S A =
      (B - localize S B) + ((A - B) - localize S (A - B)) := by
    rw [Anderson.localize_sub]; abel
  unfold tail
  simp only [MFI.opNorm_eq]
  change ‖A - localize S A‖ ≤ ‖B - localize S B‖ + _
  rw [he]
  exact (norm_add_le _ _).trans (by
    have hd : ‖A - B‖ ≤ _ := norm_lbit_sub_le U U₀ x a
    linarith [norm_sub_localize_le S (A - B)])

/-- The conditional expectation fixes any operator commuting with all sites off its support. -/
theorem localize_eq_of_commute {L : ℕ} (A : Op L) (S : Finset (Fin L))
    (hS : ∀ y, y ∉ S → ∀ Q : Matrix (Fin 2) (Fin 2) ℂ, Commute A (siteOp y Q)) :
    localize S A = A := by
  have h := Anderson.opNorm_sub_localize_le S A (fun _ => 0) (by
    intro j hj
    have e0 := (hS j hj (pauli 0)).eq
    have e2 := (hS j hj (pauli 2)).eq
    rw [e0, e2, sub_self, sub_self, MFI.opNorm_eq, norm_zero]
    exact ⟨le_refl _, le_refl _⟩)
  rw [Finset.sum_const_zero, MFI.opNorm_eq] at h
  have h0 : A - localize S A = 0 :=
    norm_le_zero_iff.mp h
  exact (sub_eq_zero.mp h0).symm

/-- A dressed site operator commuting with all observables outside `S` is fixed by localization. -/
theorem localize_lbit_eq_of_commute {L : ℕ} (U₀ : Matrix.unitaryGroup (Config L) ℂ)
    (x : Fin L) (a : Fin 3) (S : Finset (Fin L))
    (hS : ∀ y, y ∉ S → ∀ Q : Matrix (Fin 2) (Fin 2) ℂ,
      Commute (lbit U₀ x a) (siteOp y Q)) :
    localize S (lbit U₀ x a) = lbit U₀ x a :=
  localize_eq_of_commute _ S hS

/-- If `U` is close to a unitary `U₀` that dresses the Pauli at `x` into an operator
commuting with all single-site operators outside `S`, then the l-bit of `U` at `x` is
close to its localization on `S`. -/
theorem opNorm_lbit_sub_localize_le {L : ℕ} (U U₀ : Matrix.unitaryGroup (Config L) ℂ)
    (x : Fin L) (a : Fin 3) (S : Finset (Fin L))
    (hS : ∀ y, y ∉ S → ∀ Q : Matrix (Fin 2) (Fin 2) ℂ,
      Commute (star (U₀ : Op L) * siteOp x (pauli a) * (U₀ : Op L)) (siteOp y Q)) :
    opNorm (lbit U x a - localize S (lbit U x a)) ≤ 4 * ‖(U : Op L) - (U₀ : Op L)‖ := by
  have hloc := localize_lbit_eq_of_commute U₀ x a S hS
  have hdiff := norm_lbit_sub_le U U₀ x a
  -- (iii) combine
  have e3 : lbit U x a - localize S (lbit U x a) =
      (lbit U x a - lbit U₀ x a) - localize S (lbit U x a - lbit U₀ x a) := by
    rw [Anderson.localize_sub, hloc]
    abel
  rw [MFI.opNorm_eq, e3]
  have h := norm_sub_localize_le S (lbit U x a - lbit U₀ x a)
  linarith

end WeakLink