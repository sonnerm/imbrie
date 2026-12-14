import imbrie.FrozenEpochRun
import imbrie.LogSquaredLocalTerminal

/-! # Terminal settlement after a frozen-reference epoch -/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FrozenEpoch
open FiniteOrder LogCubedEpochRates

variable {γ t A ν : ℝ} {o : ℤ} {ω : Disorder} {L n w j : ℕ} {marks : Region L}

/-- The terminal error includes geometric amplification of the initial and
subsequent discarded terms. -/
theorem terminal_mass {A ν : ℝ} (warm : 16 ≤ ν) (cold : 64 ≤ A) :
    mass A (rotations ν)+error A ν (rotations ν) ≤ Real.exp (-ν*A/1024) := by
  refine (add_le_add le_rfl ?_).trans (terminal_transport_budget warm cold)
  unfold error discard
  rw [pow_succ]
  nlinarith only [Real.exp_pos (-ν*A/256)]

set_option maxHeartbeats 500000 in
/-- Termwise terminal control applies to any exact retained form with a
weighted residual bank. An empty-support scalar goes into the fitted diagonal. -/
theorem settle_banks {ι κ χ : Type} [Fintype ι] [Fintype κ] [Fintype χ]
    (γ : ℝ) (o : ℤ) (ω : Disorder) {L : ℕ} (M : Region L) (r d : ℕ)
    (D : Interaction L ι) (P : Interaction L κ) (R : Interaction L χ) (U : Frame L)
    (diag : D.RealDiagonal) (ints : D.Intervals)
    (short : ∀ j, D.term j ≠ 0 → (D.region j).card ≤ d)
    (pending : ∀ j, (P.term j).IsHermitian)
    (anchors : ∀ j, P.term j ≠ 0 → ∃ i ∈ M, P.region j ⊆ ball i r)
    (form : inEigenbasis U (boxHam γ ω o L) = bareDiagonal ω o L+D.total+P.total+R.total)
    {ε : ℝ} (ε₀ : 0 ≤ ε) (bound : R.Bounded 0 ε) :
    let paid := FiniteOrderSettlement.paid r d M
    ∃ V : Frame L, RepairLocal paid V ∧ RepairFixesExterior paid V ∧
      (∃ K : Op L, K.IsDiag ∧ ‖inEigenbasis (V*U) (boxHam γ ω o L)-K‖ ≤ (L:ℝ)*ε) ∧
      (∀ (i : Fin L) (m : ℕ), (∀ I ∈ paid, i ∈ I → I.card ≤ m) →
        ‖boxHam γ ω o L*lbit (V*U) i 2-lbit (V*U) i 2*boxHam γ ω o L‖
          ≤ 2*(2*(m:ℝ)+1)*ε) := by
  intro paid
  have baseHerm : (bareDiagonal ω o L+D.total+P.total).IsHermitian := by
    have realD : D.total.IsHermitian := by
      rw [Interaction.RealDiagonal.total_eq diag]
      exact isHermitian_diagonal_of_self_adjoint _ (by funext s; simp)
    exact ((bareDiagonal_isHermitian ω o L).add realD).add (total_hermitian P pending)
  have resHerm : R.total.IsHermitian := by
    have eq : R.total = inEigenbasis U (boxHam γ ω o L)-(bareDiagonal ω o L+D.total+P.total) := by
      rw [form]
      abel
    rw [eq]
    exact (isHermitian_inEigenbasis (boxHam_isHermitian γ ω o L)).sub baseHerm
  obtain ⟨V, localV, fixed, K, hK, settled, _⟩ :=
    FiniteOrderSettlement.settle_with_exterior ω o M r d D P U (boxHam γ ω o L) R.total
      diag ints short pending anchors form
  obtain ⟨z, normR⟩ := BlockComparison.total_mod_scalar R resHerm le_rfl bound
  let Z := (z:ℂ) • (1:Op L)
  refine ⟨V, localV, fixed, ⟨K+Z, hK.add (Matrix.isDiag_one.smul _), ?_⟩, ?_⟩
  · have stays : inEigenbasis V Z = Z := by simp [Z, inEigenbasis]
    rw [settled, add_sub_add_left_eq_sub, ← stays, ← inEigenbasis_sub, norm_inEigenbasis]
    exact normR
  · intro i m size
    let S := ball i m
    let X := lbit V i 2
    have support : MFI.SupportedOn S X := localV i 2 m size
    have card : (S.card:ℝ) ≤ 2*(m:ℝ)+1 := by exact_mod_cast MFI.card_ball_le i m
    rw [norm_commutator_lbit_of_repair hK settled i]
    calc
      _ ≤ 2*(S.card:ℝ)*ε*‖X‖ := interaction_commutator_bound bound support
      _ ≤ 2*(S.card:ℝ)*ε*1 :=
        mul_le_mul_of_nonneg_left (WeakLink.norm_lbit_le_one V i 2) (by positivity)
      _ ≤ _ := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left card (by norm_num)) ε₀

/-- Settle both generations of reserve terms in one repair frame. Scalars
on empty support are absorbed in the fitted diagonal, and the local
commutator still sees only the weighted active and discarded banks. -/
theorem settle_stage (x₀ : State γ t o ω L n n w)
    (x : Stage γ t o ω L A ν j marks
      (diagonal (fun s => (x₀.referenceEnergy s : ℂ))+x₀.P.total))
    (control : Control x₀.U x) (ν₀ : 0 ≤ ν) (level : j ≤ rotations ν)
    (r d : ℕ) (oldR : w ≤ r) (newR : width A ≤ r) (oldD : w ≤ d) (newD : width A ≤ d)
    (oldMarks : FiniteOrderHull.marks w t o L ω ⊆ marks) :
    let paid := FiniteOrderSettlement.paid r d marks
    let ε := mass A j+error A ν j
    ∃ V : Frame L, RepairLocal paid V ∧ RepairFixesExterior paid V ∧
      (∃ D : Op L, D.IsDiag ∧ ‖inEigenbasis (V*x.U) (boxHam γ ω o L)-D‖ ≤ (L:ℝ)*ε) ∧
      (∀ (i : Fin L) (m : ℕ), (∀ I ∈ paid, i ∈ I → I.card ≤ m) →
        ‖boxHam γ ω o L*lbit (V*x.U) i 2-lbit (V*x.U) i 2*boxHam γ ω o L‖
          ≤ 2*(2*(m:ℝ)+1)*ε) := by
  intro paid ε
  obtain ⟨E, eqE, _, boundE⟩ := control.localError
  let DD := x₀.D.append x.D
  let PP := x₀.P.append x.P
  let R := x.R.append E
  have diagonalDD : DD.RealDiagonal := by
    rintro (k|k)
    · exact x₀.diag k
    · exact x.diag k
  have reserveHerm (k) : (PP.term k).IsHermitian := by
    cases k with
    | inl k => exact x₀.pHerm k
    | inr k => exact x.pHerm k
  have diagonalWidth : ∀ k, DD.term k ≠ 0 → (DD.region k).card ≤ d := by
    rintro (k|k) nz
    · exact (x₀.dw k nz).trans oldD
    · exact (x.dw k nz).trans newD
  have anchors : ∀ k, PP.term k ≠ 0 → ∃ i ∈ marks, PP.region k ⊆ ball i r := by
    rintro (k|k) nz
    · obtain ⟨i, hit, fit⟩ := x₀.marked k nz
      exact ⟨i, oldMarks hit, fit.trans (ball_subset_ball (by simpa using oldR))⟩
    · obtain ⟨i, hit, fit⟩ := x.marked k nz
      exact ⟨i, hit, fit.trans (ball_subset_ball (by simpa using newR))⟩
  have form : inEigenbasis x.U (boxHam γ ω o L) =
      bareDiagonal ω o L + DD.total + PP.total + R.total := by
    refine x.form.trans ((congrArg (fun D : Op L =>
      D+x₀.P.total+x.D.total+x.P.total+x.R.total+x.E) x₀.reference_eq).trans ?_)
    simp only [DD, PP, R, Interaction.append_total, eqE]
    abel
  have wgt := weights ν₀ level
  have R0 : R.Bounded 0 ε := Interaction.bounded_append
    (control.wr.weaken (by linarith only [wgt.1, ν₀]))
    (boundE.weaken (by linarith only [wgt.2.1, ν₀]))
  have ε₀ : 0 ≤ ε := add_nonneg (Real.exp_pos _).le (error_nonneg ..)
  exact settle_banks γ o ω marks r d DD PP R x.U diagonalDD
    (Interaction.intervals_append x₀.di x.di) diagonalWidth reserveHerm anchors form ε₀ R0

end ImbrieModel.Multiscale.FrozenEpoch
