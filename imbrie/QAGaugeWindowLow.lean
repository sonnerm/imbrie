import imbrie.QAGaugeWindowBump
import imbrie.PXWeak

/-! # The low-frequency identity for a local reference

In a non-diagonal partner the remaining error is exactly the
commutator with the off-diagonal part of the local reference.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX

namespace QAGauge

variable {L : ℕ} {D D' X X' : Op L} {δ δ' : ℝ}
  {χ : Birth.Stage.Cutoff}

def localInverse (χ : Birth.Stage.Cutoff) (δ : ℝ) (D X : Op L) :=
  AHMultiplier.schur (fun t => (fW χ δ t : ℂ)) (fun s => (D s s).re) X

def localLow (χ : Birth.Stage.Cutoff) (δ : ℝ) (D X : Op L) :=
  AHMultiplier.schur (AHMultiplier.residualBump χ) (fun s => (D s s).re / δ) X

theorem localLow_eq (χ : Birth.Stage.Cutoff) (hδ : δ ≠ 0) (hD : D.IsHermitian) (X : Op L) :
    X + PX.comm (localInverse χ δ D X) (pinch D) = localLow χ δ D X := by
  have hd : ∀ s, D s s = ((D s s).re : ℂ) := fun s => (Complex.conj_eq_iff_re.1 (hD.apply s s)).symm
  have hf (x : ℝ) : x * fW χ δ x = χ.χ (x/δ) := by
    rw [fW_of_ne χ hδ]
    unfold Birth.Stage.Cutoff.fδ
    by_cases hx : x = 0
    · rw [hx]
      simp [χ.zero 0 (by simp)]
    · field_simp
  ext s t
  rw [Matrix.add_apply, PX.comm, Matrix.sub_apply,pinch,Matrix.mul_diagonal,Matrix.diagonal_mul,hd s,hd t]
  have he : (((D s s).re - (D t t).re : ℝ) : ℂ) * ((fW χ δ ((D s s).re - (D t t).re) : ℝ) : ℂ) =
      ((χ.χ (((D s s).re - (D t t).re) / δ) : ℝ) : ℂ) := by exact_mod_cast hf _
  simp only [localLow,localInverse,AHMultiplier.schur,AHMultiplier.residualBump,
    AHMultiplier.residualSymbol,HasCompactSupport.toSchwartzMap_toFun,← sub_div]
  push_cast at he ⊢
  linear_combination (-(X s t)) * he

theorem localLow_diag (χ : Birth.Stage.Cutoff) (hδ : δ ≠ 0)
    (hD : D.IsHermitian) (hd : D.IsDiag) (X : Op L) :
    PX.comm (localInverse χ δ D X) D = localLow χ δ D X - X := by
  have h0 := localLow_eq χ hδ hD X
  have h : pinch D = D := hd.diagonal_diag
  rw [h] at h0
  exact eq_sub_of_add_eq (by rw [add_comm]; exact h0)

theorem localLow_diff (χ : Birth.Stage.Cutoff) {M c : ℝ} (hM : 0 ≤ M)
    (he : ∀ u, |(D' u u).re / δ' - (D u u).re / δ - c| ≤ M) :
    ‖localLow χ δ' D' X' - localLow χ δ D X‖ ≤
      AHMultiplier.cost (AHMultiplier.residualBump χ) * ‖X' - X‖ +
        bumpPrice (AHMultiplier.residualBump χ) * M * ‖X‖ :=
  bump_motion _ _ _ _ _ hM he

theorem localLow_norm (χ : Birth.Stage.Cutoff) (hδ : δ ≠ 0)
    (hD : D.IsHermitian) (hd : D.IsDiag) (X : Op L) :
    ‖PX.comm (localInverse χ δ D X) D‖ ≤
      (AHMultiplier.cost (AHMultiplier.residualBump χ) + 1) * ‖X‖ := by
  rw [localLow_diag χ hδ hD hd,add_mul,one_mul]
  exact (norm_sub_le _ _).trans (add_le_add (AHMultiplier.schur_bound _ _ _) le_rfl)

end QAGauge
