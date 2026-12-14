import imbrie.ext.anderson.CoordinateAction
import imbrie.ext.anderson.Ensemble

/-! Exact conservation on the full spin space for the unit-hopping Anderson chain. -/
noncomputable section
open Matrix MBL Finset
open Set.powersetCard
namespace Anderson

theorem exists_configOf {L : ℕ} (c : Config L) :
    ∃ (n : Fin (L+1)) (s : Fin n.val ↪o Fin L), c = configOf s := by
  rcases h : (sectorIndex L) c with ⟨n,t⟩
  refine ⟨n, ofFinEmbEquiv.symm t, (sectorIndex L).injective ?_⟩
  rw [sectorIndex_configOf, Equiv.apply_symm_apply, h]

private theorem same_sector_amplitude {L : ℕ} (v : Fin L → ℝ) {n : Fin (L+1)}
    (s m : Fin n.val ↪o Fin L) :
    (star (dressing v : Op L)) (configOf s) (configOf m) =
      (slater (labeledBasis v) m s : ℂ) := by
  rw [dressing_adjoint_apply, sectorIndex_configOf, sectorIndex_configOf, Matrix.blockDiagonal'_apply_eq, sectorBasis_apply]
  simp

private theorem different_sector_amplitude {L : ℕ} (v : Fin L → ℝ) {n q : Fin (L+1)}
    (hne : n ≠ q) (s : Fin n.val ↪o Fin L) (m : Fin q.val ↪o Fin L) :
    (star (dressing v : Op L)) (configOf s) (configOf m) = 0 := by
  rw [dressing_adjoint_apply, sectorIndex_configOf, sectorIndex_configOf, Matrix.blockDiagonal'_apply_ne _ _ _ hne]
  rfl

def orbitalEnergy {L : ℕ} (v : Fin L → ℝ) (i : Fin L) : ℝ :=
  (oneParticle_isHermitian v).eigenvalues ((weightsOfBasis (eigenbasis v)).labeling i)

private def sectorEnergy {L : ℕ} (v : Fin L → ℝ) (t : Sectors L) : ℂ :=
  ∑ k, (orbitalEnergy v (ofFinEmbEquiv.symm t.2 k) : ℂ)

def configurationEnergy {L : ℕ} (v : Fin L → ℝ) (t : Config L) : ℂ :=
  sectorEnergy v (sectorIndex L t)

/-- Each column of the adjoint dressing is an exact eigenvector of the original
computational-basis spin Hamiltonian, with its occupied-orbital energy sum. -/
theorem spin_eigenvector (L : ℕ) (ω : Disorder) (t : Config L) :
    spinFamily L ω *ᵥ (star (spinDressing L ω : Op L)).col t =
      configurationEnergy (fun i : Fin L => ω i.val) t • (star (spinDressing L ω : Op L)).col t := by
  let v (i : Fin L) := ω i.val
  obtain ⟨q,m,rfl⟩ := exists_configOf t
  funext c
  obtain ⟨n,s,rfl⟩ := exists_configOf c
  let ψ := (star (dressing v : Op L)).col (configOf m)
  change (hamiltonian (fun i (_ : Unit) => ω i) L () *ᵥ ψ) (configOf s) =
    configurationEnergy v (configOf m) * ψ (configOf s)
  by_cases hn : n = q
  · subst q
    let F (u : Fin n.val → Fin L) := (slater (labeledBasis v) m u : ℂ)
    have hr (u : Fin n.val ↪o Fin L) : ψ (configOf u) = F u := same_sector_amplitude v u m
    have hc (a b : Fin n.val) (hab : a ≠ b) :
        F (Function.update (s : Fin n.val → Fin L) a (s b)) = 0 := by
      simp [F, slater_update_collision _ _ _ hab]
    rw [spin_action_on_sector ω s ψ F hr hc, hr]
    have he := slater_eigenfunction (oneParticle v) (labeledBasis v) (orbitalEnergy v)
      (labeledBasis_mulVec v) m s
    have hE : configurationEnergy v (configOf m) = ∑ a, (orbitalEnergy v (m a) : ℂ) := by
      rw [configurationEnergy, sectorIndex_configOf]
      simp [sectorEnergy]
    rw [hE]
    simpa only [Complex.ofReal_mul, Complex.ofReal_sum] using congrArg Complex.ofReal he
  · have hr (u : Fin n.val ↪o Fin L) : ψ (configOf u) = 0 :=
      different_sector_amplitude v hn u m
    rw [spin_action_on_sector ω s ψ (fun _ => 0) hr (by simp), hr]
    simp

/-- The concrete Anderson dressing diagonalizes the model for all lengths and
all real potentials, independently of their distribution. -/
theorem spin_diagonalization (L : ℕ) (ω : Disorder) :
    (spinDressing L ω : Op L) * spinFamily L ω * star (spinDressing L ω : Op L) =
      Matrix.diagonal (configurationEnergy (fun i : Fin L => ω i.val)) := by
  let u := (spinDressing L ω : Op L)
  let d := Matrix.diagonal (configurationEnergy (fun i : Fin L => ω i.val))
  have he : spinFamily L ω * star u = star u * d := by
    ext s t
    have h := congrFun (spin_eigenvector L ω t) s
    rw [show d = Matrix.diagonal _ from rfl, Matrix.mul_diagonal, mul_comm]
    exact h
  change u * spinFamily L ω * star u = d
  rw [mul_assoc, he, ← mul_assoc, show u * star u = 1 from (spinDressing L ω).property.2, one_mul]

theorem spin_conservation (L : ℕ) (ω : Disorder) (i : Fin L) :
    Commute (spinFamily L ω) (lbit (spinDressing L ω) i 2) := by
  apply commute_lbit_of_diagonal
  rw [spin_diagonalization]
  exact Matrix.isDiag_diagonal _

end Anderson
