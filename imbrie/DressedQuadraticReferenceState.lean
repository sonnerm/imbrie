import imbrie.DressedQuadraticReference
import imbrie.FiniteOrderState

/-! # Installed-reference certificates for a finite-order state family -/

noncomputable section

open MBL Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical

namespace ImbrieModel.Multiscale.FiniteOrder

/-- The common data used to test the installed diagonal of a sampled state.
The field comparison is conditional on a clear pivot at both endpoints. -/
structure InstalledReference (o : ℤ) (L : ℕ) where
  energy : Disorder → Config L → ℝ
  paid : Disorder → Hulls L
  collar : ℕ
  slope : ℝ
  measurable_energy : ∀ s, Measurable fun ω => energy ω s
  local_gaps : ∀ ω S, LocalEnergyDifferences (energy ω) S (pad collar S)
  response : GapResponse o paid energy slope

variable {γ t : ℝ} {o : ℤ} {ω : Disorder} {L n k w : ℕ} {marks : Region L}

/-- A sampled state agrees with a certificate when the real spectrum of its
installed diagonal is the specified energy function on the spin labels. -/
def InstalledReference.Matches (ref : InstalledReference o L)
    (x : State γ t o ω L n k w marks) : Prop :=
  x.referenceEnergy = ref.energy ω

theorem InstalledReference.matches_of_diagonal (ref : InstalledReference o L)
    (x : State γ t o ω L n k w marks)
    (eq : diagonal (fun s => (ref.energy ω s : ℂ)) = bareDiagonal ω o L + x.D.total) :
    ref.Matches x := by
  have mat := x.reference_eq.trans eq.symm
  funext s
  have ent := congrArg (fun T : Op L => (T s s).re) mat
  simpa only [Matrix.diagonal_apply_eq, Complex.ofReal_re] using ent

theorem InstalledReference.diagonal_eq (ref : InstalledReference o L)
    {x : State γ t o ω L n k w marks} (h : ref.Matches x) :
    diagonal (fun s => (ref.energy ω s : ℂ)) = bareDiagonal ω o L + x.D.total := by
  rw [← h]
  exact x.reference_eq

/-- The certificate for the actual first installed diagonal. Its spin
collar is two sites and its field response is quadratic in the first ratio. -/
def InstalledReference.quadratic (γ : ℝ) {ε : ℝ} (hε : 0 < ε) (o : ℤ) (L : ℕ) :
    InstalledReference o L where
  energy := DressedQuadraticReference.energy γ ε o
  paid := quadraticFootprints L o ε
  collar := 2
  slope := 4 * (|γ|/ε)^2
  measurable_energy := DressedQuadraticReference.measurable_energy γ ε o
  local_gaps ω S := DressedQuadraticReference.gap_local_on γ ε o ω S (pad 2 S) le_rfl
  response := DressedQuadraticReference.response γ hε o L

theorem InstalledReference.quadratic_matches
    (x : State γ t o ω L n k w marks)
    (h : x.D.total = (QuadraticTrial.diagonalBank γ t o ω L).total) :
    (InstalledReference.quadratic γ (Real.exp_pos (-t/20)) o L).Matches x := by
  apply InstalledReference.matches_of_diagonal
  rw [h]
  exact DressedQuadraticReference.diagonal_eq_physical γ t o ω L

end ImbrieModel.Multiscale.FiniteOrder
