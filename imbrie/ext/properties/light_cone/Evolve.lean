import imbrie.ext.properties.light_cone.Basic
import imbrie.ext.properties.Imbrie

/-!
# Heisenberg evolution under a Hermitian Hamiltonian

* `MBL.norm_evolve_le`: the evolution is a contraction.
* `MBL.norm_evolve_sub_le`: `‖A(t) - A‖ ≤ |t| ‖[H, A]‖`.
* `MBL.evolve_add_eq_comp`: commuting Hamiltonians evolve one after the other.
* `MBL.inEigenbasis_evolve`: the evolution in a rotated frame.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace MBL

variable {L : ℕ}

theorem evolve_sub (H : Op L) (t : ℝ) (A B : Op L) :
    evolve H t (A - B) = evolve H t A - evolve H t B := by
  simp only [evolve, mul_sub, sub_mul]

theorem evolve_add (H : Op L) (t : ℝ) (A B : Op L) :
    evolve H t (A + B) = evolve H t A + evolve H t B := by
  simp only [evolve, mul_add, add_mul]

/-- Commuting Hamiltonians evolve one after the other. -/
theorem evolve_add_eq_comp {H₁ H₂ : Op L} (h : Commute H₁ H₂) (t : ℝ) (A : Op L) :
    evolve (H₁ + H₂) t A = evolve H₁ t (evolve H₂ t A) := by
  unfold evolve
  generalize ((t : ℂ) * Complex.I) = c
  have h1 : NormedSpace.exp (c • (H₁ + H₂)) =
      NormedSpace.exp (c • H₁) * NormedSpace.exp (c • H₂) := by
    rw [smul_add]
    exact Matrix.exp_add_of_commute _ _ ((h.smul_left c).smul_right c)
  have h2 : NormedSpace.exp ((-c) • (H₁ + H₂)) =
      NormedSpace.exp ((-c) • H₂) * NormedSpace.exp ((-c) • H₁) := by
    rw [smul_add, add_comm]
    exact Matrix.exp_add_of_commute _ _ ((h.symm.smul_left (-c)).smul_right (-c))
  rw [h1, h2]
  simp only [mul_assoc]

theorem star_exp_smul {H : Op L} (hH : H.IsHermitian) (t : ℝ) :
    star (NormedSpace.exp (((t : ℂ) * Complex.I) • H)) =
      NormedSpace.exp ((-((t : ℂ) * Complex.I)) • H) := by
  rw [star_eq_conjTranspose, ← Matrix.exp_conjTranspose, conjTranspose_smul, hH.eq]
  congr 2
  simp

theorem norm_exp_smul_le {H : Op L} (hH : H.IsHermitian) (t : ℝ) :
    ‖NormedSpace.exp (((t : ℂ) * Complex.I) • H)‖ ≤ 1 := by
  refine MFI.norm_le_one_of_star_mul_self _ ?_
  rw [star_exp_smul hH]
  have h := exp_smul_mul_exp_neg_smul (-((t : ℂ) * Complex.I)) H
  rwa [neg_neg] at h

theorem norm_exp_neg_smul_le {H : Op L} (hH : H.IsHermitian) (t : ℝ) :
    ‖NormedSpace.exp ((-((t : ℂ) * Complex.I)) • H)‖ ≤ 1 := by
  have h := norm_exp_smul_le hH (-t)
  have e : (((-t : ℝ) : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) := by
    push_cast
    ring
  rwa [e] at h

/-- The evolution under a Hermitian Hamiltonian is a contraction. -/
theorem norm_evolve_le {H : Op L} (hH : H.IsHermitian) (t : ℝ) (A : Op L) :
    ‖evolve H t A‖ ≤ ‖A‖ := by
  unfold evolve
  have h1 := norm_exp_smul_le hH t
  have h2 := norm_exp_neg_smul_le hH t
  calc
    _ ≤ ‖NormedSpace.exp (((t : ℂ) * Complex.I) • H) * A‖ *
          ‖NormedSpace.exp ((-((t : ℂ) * Complex.I)) • H)‖ := norm_mul_le _ _
    _ ≤ ‖NormedSpace.exp (((t : ℂ) * Complex.I) • H)‖ * ‖A‖ *
          ‖NormedSpace.exp ((-((t : ℂ) * Complex.I)) • H)‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 1 * ‖A‖ * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 (norm_nonneg _)
        (by positivity)
    _ = ‖A‖ := by ring

/-- Heisenberg evolution differentiates to the evolved commutator. -/
theorem hasDerivAt_evolve (H Q : Op L) (t : ℝ) :
    HasDerivAt (fun u : ℝ => evolve H u Q)
      (Complex.I • evolve H t (H*Q-Q*H)) t := by
  have : CompleteSpace (Op L) := FiniteDimensional.complete ℂ _
  obtain ⟨Y, hYdef⟩ : ∃ Y : Op L, Y = Complex.I • H := ⟨_, rfl⟩
  have hY : ∀ τ : ℝ, τ • Y = ((τ : ℂ) * Complex.I) • H := by
    intro τ
    rw [hYdef, mul_smul, Complex.coe_smul]
  have hY' : ∀ τ : ℝ, τ • (-Y) = (-((τ : ℂ) * Complex.I)) • H := by
    intro τ
    rw [smul_neg, hY, neg_smul]
  have hf : ∀ τ : ℝ, evolve H τ Q =
      NormedSpace.exp (τ • Y) * Q * NormedSpace.exp (τ • (-Y)) := by
    intro τ
    rw [hY, hY']
    rfl
  have hd : ∀ τ : ℝ, HasDerivAt (fun u : ℝ => evolve H u Q)
      (NormedSpace.exp (τ • Y) * Y * Q * NormedSpace.exp (τ • (-Y)) +
        NormedSpace.exp (τ • Y) * Q * (-Y * NormedSpace.exp (τ • (-Y)))) τ := by
    intro τ
    have h := ((hasDerivAt_exp_smul_const Y τ).mul_const Q).mul
      (hasDerivAt_exp_smul_const' (-Y) τ)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall hf)
  specialize hd t
  have e : NormedSpace.exp (t • Y) * Y * Q * NormedSpace.exp (t • (-Y)) +
        NormedSpace.exp (t • Y) * Q * (-Y * NormedSpace.exp (t • (-Y))) =
        Complex.I • (NormedSpace.exp (t • Y) * (H * Q - Q * H) *
          NormedSpace.exp (t • (-Y))) := by
      rw [hYdef]
      simp only [mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg,
        smul_sub]
      abel
  rw [e, hY, hY'] at hd
  exact hd

/-- Duhamel bound: `‖A(t) - A‖ ≤ |t| ‖[H, A]‖`. -/
theorem norm_evolve_sub_le {H : Op L} (hH : H.IsHermitian) (t : ℝ) (A : Op L) :
    ‖evolve H t A - A‖ ≤ |t| * ‖H * A - A * H‖ := by
  have hbound (τ : ℝ) :
      ‖Complex.I • evolve H τ (H * A - A * H)‖ ≤ ‖H * A - A * H‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact norm_evolve_le hH τ _
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => evolve H u A) (s := Set.univ) (x := 0) (y := t)
    (fun τ _ => (hasDerivAt_evolve H A τ).hasDerivWithinAt) (fun τ _ => hbound τ) convex_univ
    (Set.mem_univ _) (Set.mem_univ _)
  simp only [evolve_zero_time, sub_zero, Real.norm_eq_abs] at hmv
  rw [mul_comm]
  exact hmv

/-- The evolution in the frame rotated by `U`. -/
theorem inEigenbasis_evolve (U : Matrix.unitaryGroup (Config L) ℂ) (H A : Op L) (t : ℝ) :
    Imbrie.inEigenbasis U (evolve H t A) =
      evolve (Imbrie.inEigenbasis U H) t (Imbrie.inEigenbasis U A) := by
  have hinv : (U : Op L)⁻¹ = star (U : Op L) :=
    Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self U)
  have hunit : IsUnit (U : Op L) := (Unitary.toUnits U).isUnit
  have hexp : ∀ c : ℂ, NormedSpace.exp (c • Imbrie.inEigenbasis U H) =
      (U : Op L) * NormedSpace.exp (c • H) * star (U : Op L) := by
    intro c
    have h := Matrix.exp_conj (U : Op L) (c • H) hunit
    rw [hinv] at h
    rw [← h]
    simp only [Imbrie.inEigenbasis, Matrix.mul_smul, Matrix.smul_mul]
  have h1 : star (U : Op L) * (U : Op L) = 1 := Unitary.coe_star_mul_self U
  unfold evolve
  rw [hexp, hexp]
  unfold Imbrie.inEigenbasis
  calc
    _ = (U : Op L) * NormedSpace.exp (((t : ℂ) * Complex.I) • H) *
          (1 * (A * (1 * (NormedSpace.exp ((-((t : ℂ) * Complex.I)) • H) *
            star (U : Op L))))) := by
      simp only [one_mul, mul_assoc]
    _ = _ := by
      rw [← h1]
      simp only [mul_assoc]

end MBL
