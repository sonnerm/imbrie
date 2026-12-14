import imbrie.ext.bounded_mbl.Basic
import imbrie.ext.bounded_mbl.GapRepair

/-!
# A finite starting scale for the bounded-disorder chain

Retain the full Ising interaction in the unperturbed diagonal. On an open box of
`m` sites only the `m - 1` hopping terms contribute to the comparison residual.
-/

open Matrix MBL MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace BoundedMBL

/-- Removing the hopping costs at most `2 |J|` per bond, uniformly in the fields and `Δ`. -/
theorem norm_boxHam_sub_zero_le (J Δ : ℝ) (ω : Disorder) (o m : ℕ) :
    ‖boxHam J Δ ω o m - boxHam 0 Δ ω o m‖ ≤ (m - 1 : ℕ) * (2 * |J|) := by
  have hpair (i j : Fin m) (a : Fin 3) : ‖siteOp i (pauli a) * siteOp j (pauli a)‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_mul (Anderson.norm_siteOp_pauli_le i a)
      (Anderson.norm_siteOp_pauli_le j a) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hhop (i j : Fin m) : ‖(J : ℂ) • hop i j‖ ≤ 2 * |J| := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    have hh : ‖hop i j‖ ≤ 2 :=
      (norm_add_le _ _).trans ((add_le_add (hpair i j 0) (hpair i j 1)).trans_eq (by norm_num))
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
  unfold boxHam chainHam
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum
    (g := fun i : Fin m => if i.val + 1 < m then 2 * |J| else 0) fun i _ => ?_) ?_)
  · by_cases hi : i.val + 1 < m
    · simpa [hi] using hhop i ⟨i.val + 1, hi⟩
    · simp [hi]
  · cases m with
    | zero => simp
    | succ k =>
      rw [Fin.sum_univ_castSucc]
      simp

/-- An exact diagonalizer of the standalone interval within `r` of the identity. -/
def BoxNearIdentity (J Δ : ℝ) (ω : Disorder) (o m : ℕ) (r : ℝ) : Prop :=
  ∃ U : Matrix.unitaryGroup (Config m) ℂ,
    (∃ d, (U : Op m) * boxHam J Δ ω o m * star (U : Op m) = diagonal d) ∧ ‖(U : Op m) - 1‖ ≤ r

/-- Real computational-basis energies of the zero-hopping physical box. -/
def bareEnergy (Δ : ℝ) (ω : Disorder) (o m : ℕ) (s : Config m) : ℝ :=
  (boxHam 0 Δ ω o m s s).re

theorem boxHam_zero_diagonal (Δ : ℝ) (ω : Disorder) (o m : ℕ) :
    boxHam 0 Δ ω o m = diagonal (fun s => (bareEnergy Δ ω o m s : ℂ)) := by
  ext s t
  by_cases hst : s = t
  · subst t
    rw [diagonal_apply_eq]
    exact ((boxHam_isHermitian 0 Δ ω o m).coe_re_apply_self s).symm
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hst
    rw [diagonal_apply_ne _ hst]
    exact HeavyTail.apply_eq_zero_of_commute_z _ j (commute_chainHam_zero Δ m _ j) s t hj

/-- Transfer a gap of the physical box to the classical energies in the same box. -/
theorem BoxSep.bare_gap {J Δ δ η : ℝ} {ω : Disorder} {o m : ℕ}
    (hbox : BoxSep J Δ ω o m δ) (hδ : 0 < δ) (hhop : (m-1 : ℕ) * (2*|J|) ≤ η)
    (hsmall : 4*η ≤ δ) (s t : Config m) (hst : s ≠ t) :
    δ-2*η ≤ |bareEnergy Δ ω o m s - bareEnergy Δ ω o m t| := by
  apply hbox.gap_of_residual hδ hsmall (1 : Op m) (by simp) _ _ s t hst
  simpa only [Matrix.mul_one, Matrix.one_mul, ← boxHam_zero_diagonal] using
    (norm_boxHam_sub_zero_le J Δ ω o m).trans hhop

/-- A separated exact box has a near-identity diagonalizer if its total hopping is small
relative to its gap. The gap assumption concerns the Hamiltonian at the actual hopping `J`. -/
theorem BoxSep.nearIdentity {J Δ δ η : ℝ} {ω : Disorder} {o m : ℕ}
    (hbox : BoxSep J Δ ω o m δ) (hδ : 0 < δ) (hhop : (m - 1 : ℕ) * (2 * |J|) ≤ η)
    (hsmall : 10 * η ≤ δ) : BoxNearIdentity J Δ ω o m (4 * (2 : ℝ) ^ m * η / (δ - 2 * η)) := by
  classical
  let H₀ := boxHam 0 Δ ω o m
  let V := boxHam J Δ ω o m - H₀
  let e := fun s : Config m => (H₀ s s).re
  have hH₀ := boxHam_isHermitian 0 Δ ω o m
  have hdiag : H₀ = diagonal (fun s => (e s : ℂ)) := boxHam_zero_diagonal Δ ω o m
  have hV : ‖V‖ ≤ η := (norm_boxHam_sub_zero_le J Δ ω o m).trans hhop
  have hη : 0 ≤ η := (norm_nonneg _).trans hV
  have hgap := hbox.bare_gap hδ hhop (by linarith)
  obtain ⟨U, hd, hn⟩ := WeakLink.exists_unitary_near H₀ V hH₀
    ((boxHam_isHermitian J Δ ω o m).sub hH₀) 1 e (by simpa using hdiag) (δ - 2 * η) η
    (by linarith) hgap hV (by linarith)
  have heq : H₀ + V = boxHam J Δ ω o m := by
    dsimp [V]
    abel
  refine ⟨U, heq ▸ hd, ?_⟩
  simpa [Config, Fintype.card_fun] using hn

/-- Correcting the identity basis with the gap of the physical box costs at
most `8η/δ`, where `η` bounds the sum of the bare hopping norms. -/
theorem BoxSep.nearIdentity_uniform {J Δ δ η : ℝ} {ω : Disorder} {o m : ℕ}
    (hbox : BoxSep J Δ ω o m δ) (hδ : 0 < δ) (hhop : (m-1 : ℕ)*(2*|J|) ≤ η)
    (hsmall : 4*η ≤ δ) : BoxNearIdentity J Δ ω o m (8*η/δ) := by
  obtain ⟨V,hd,hn⟩ := hbox.correct_basis_uniform hδ hsmall 1 (bareEnergy Δ ω o m) (by
    simpa [MBL.Imbrie.inEigenbasis,← boxHam_zero_diagonal] using (norm_boxHam_sub_zero_le J Δ ω o m).trans hhop)
  exact ⟨V,⟨_,hd.diagonal_diag.symm⟩,hn⟩

theorem LLA.law_not_nearIdentity_uniform_le {J Δ ν C δ η : ℝ} (h : LLA J Δ ν C) (o m : ℕ)
    (hδ : 0 < δ) (hhop : (m-1 : ℕ)*(2*|J|) ≤ η) (hsmall : 4*η ≤ δ) :
    law {ω | ¬ BoxNearIdentity J Δ ω o m (8*η/δ)} ≤ ENNReal.ofReal (δ^ν * C^m) := by
  apply (measure_mono ?_).trans (h o m δ hδ)
  intro ω hbad hbox
  exact hbad (BoxSep.nearIdentity_uniform hbox hδ hhop hsmall)

/-- Under LLA, failure of the finite-box starting step has outer probability at most
`δ ^ ν * C ^ m` for each fixed interval. -/
theorem LLA.law_not_nearIdentity_le {J Δ ν C δ η : ℝ} (h : LLA J Δ ν C) (o m : ℕ)
    (hδ : 0 < δ) (hhop : (m - 1 : ℕ) * (2 * |J|) ≤ η) (hsmall : 10 * η ≤ δ) :
    law {ω | ¬ BoxNearIdentity J Δ ω o m (4 * (2 : ℝ) ^ m * η / (δ - 2 * η))} ≤
      ENNReal.ofReal (δ ^ ν * C ^ m) := by
  refine (measure_mono ?_).trans (h o m δ hδ)
  intro ω hbad hbox
  exact hbad (BoxSep.nearIdentity hbox hδ hhop hsmall)

end BoundedMBL
