import imbrie.LogPowerFamily
import imbrie.LogPowerStateHandoff

/-! # Physical reach of the canonical family recurrence -/

noncomputable section
open MBL MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.LogPower.Family
open LogCubedEpochRates FrozenEpoch LogCubedEpochFootprint

variable {P : DisorderLaw} {γ t sd sx : ℝ} {o : ℤ} {L k : ℕ}

def banks (f : Family P γ t o L k sd sx) (ω : Disorder) (j : ℕ) : Banks L :=
  Banks.run (f.reference.energy ω) (gapFloor (exponent k t)) (inheritedCollar t k)
    (width (exponent k t)) ((f.history.certificate.pad f.oldPad).mask ω)
    (f.reference.local_gaps ω) (f.X ω) j

theorem physical_energy (f : Family P γ t o L k sd sx) (ω : Disorder)
    (z : LogPower.State γ t o (clipTransverse ω) L (exponent k t) (initialWeight k t)
      (inheritedCollar t k) (inheritedReserve t k) (f.history.certificate.mask ω) (transportLoss k))
    (dEq : z.D = f.D ω) : z.energy = f.reference.energy ω := by
  funext s
  simp only [LogPower.State.energy,reference,dEq,clipTransverse_bare]

/-- Each canonical prefix is represented by the reached physical stage,
including the transported discarded bank. -/
theorem banks_reached (f : Family P γ t o L k sd sx)
    (room : Room (exponent k t) (initialWeight k t) (inheritedCollar t k))
    (small : ∀ j < rotations (initialWeight k t),
      2*generatorMass (exponent k t) j ≤ 1/((transportSlots k (initialWeight k t):ℝ)+1))
    {marks : Region L} (ω : Disorder)
    (cover : Covers (f.reference.energy ω) (gapFloor (exponent k t)) (inheritedCollar t k)
      (width (exponent k t)) ((f.history.certificate.pad f.oldPad).mask ω) marks)
    (j : ℕ) (limit : j ≤ rotations (initialWeight k t)) :
    ∃ z : LogPower.State γ t o (clipTransverse ω) L (exponent k t) (initialWeight k t)
        (inheritedCollar t k) (inheritedReserve t k) (f.history.certificate.mask ω) (transportLoss k),
      z.D = f.D ω ∧ z.X = f.X ω ∧
      ∃ x : Stage γ t o (clipTransverse ω) L (exponent k t) (initialWeight k t) j marks
        (diagonal (fun s => (f.reference.energy ω s:ℂ)) + z.P.total),
        Control z.U x (transportSlots k (initialWeight k t)) ∧ (f.banks ω j).Represents x := by
  obtain ⟨z,hd,hx⟩ := f.physical ω
  have energy := f.physical_energy ω z hd
  have form := z.installed_form
  rw [energy,hx] at form
  obtain ⟨x,h,rep⟩ := Banks.run_reached room small (f.reference.energy ω) z.P
    (z.reserve_inside_padding f.reserveFits) (f.reference.local_gaps ω) cover z.U (f.X ω)
    (hx ▸ z.sourceIntervals) (hx ▸ z.sourceHerm) (hx ▸ z.sourceMass) form j limit
  exact ⟨z,hd,hx,x,h,rep⟩

/-- Pass the complete reached state to the next scheduled mass, weight,
collar, and transport allowance, with canonical diagonal and source. -/
theorem next_physical (f : Family P γ t o L k sd sx)
    (room : Room (exponent k t) (initialWeight k t) (inheritedCollar t k))
    (small : ∀ j < rotations (initialWeight k t),
      2*generatorMass (exponent k t) j ≤ 1/((transportSlots k (initialWeight k t):ℝ)+1))
    (dNext : max (inheritedCollar t k) (width (exponent k t)) = inheritedCollar t (k+1))
    (rNext : max (inheritedReserve t k) (width (exponent k t)) = inheritedReserve t (k+1))
    (history : LogPowerHull.History P o L)
    (grow : ∀ ω, f.history.certificate.mask ω ⊆ history.certificate.mask ω)
    (cover : ∀ ω, Covers (f.reference.energy ω) (gapFloor (exponent k t))
      (inheritedCollar t k) (width (exponent k t)) ((f.history.certificate.pad f.oldPad).mask ω)
      (history.certificate.mask ω)) :
    ∀ ω, ∃ y : LogPower.State γ t o (clipTransverse ω) L (exponent (k+1) t) (initialWeight (k+1) t)
        (inheritedCollar t (k+1)) (inheritedReserve t (k+1)) (history.certificate.mask ω) (transportLoss (k+1)),
      let b := f.banks ω (rotations (initialWeight k t))
      y.D = ((f.D ω).append b.D).bySupport ∧ y.X = (b.R.append b.E).bySupport.hermitianPart := by
  intro ω
  obtain ⟨z,hD,hX⟩ := f.physical ω
  have energy := f.physical_energy ω z hD
  have sub : pad (inheritedReserve t k) (f.history.certificate.mask ω) ⊆
      (f.history.certificate.pad f.oldPad).mask ω := by
    intro i hit
    obtain ⟨j,hj,hij⟩ := Finset.mem_biUnion.mp hit
    exact Finset.mem_biUnion.mpr ⟨j,hj,ball_subset_ball (by simpa using f.reserveFits) hij⟩
  obtain ⟨y,dy,_,xy⟩ := advance_state_canonical z room (grow ω) _ sub
    (by simpa only [energy] using cover ω) small (slots_price k (initialWeight k t))
  let b := Banks.run z.energy (gapFloor (exponent k t)) (inheritedCollar t k)
    (width (exponent k t)) ((f.history.certificate.pad f.oldPad).mask ω) z.local_gaps
    z.X (rotations (initialWeight k t))
  have runEq {e e' : Config L → ℝ} (eq : e = e')
      (loc : ∀ F, LocalEnergyDifferences e F (pad (inheritedCollar t k) F))
      (loc' : ∀ F, LocalEnergyDifferences e' F (pad (inheritedCollar t k) F)) :
      Banks.run e (gapFloor (exponent k t)) (inheritedCollar t k) (width (exponent k t))
        ((f.history.certificate.pad f.oldPad).mask ω) loc (f.X ω) (rotations (initialWeight k t)) =
      Banks.run e' (gapFloor (exponent k t)) (inheritedCollar t k) (width (exponent k t))
        ((f.history.certificate.pad f.oldPad).mask ω) loc' (f.X ω) (rotations (initialWeight k t)) := by
    subst e'
    rfl
  have canonicalEq : b = f.banks ω (rotations (initialWeight k t)) := by
    unfold b banks
    rw [hX]
    exact runEq energy _ _
  have before : ∃ y : LogPower.State γ t o (clipTransverse ω) L
      (initialWeight k t*exponent k t/1024) (initialWeight k t/1024)
      (max (inheritedCollar t k) (width (exponent k t))) (max (inheritedReserve t k) (width (exponent k t)))
      (history.certificate.mask ω) (transportLoss k+epochLoss k),
      y.D = ((f.D ω).append (f.banks ω (rotations (initialWeight k t))).D).bySupport ∧
      y.X = ((f.banks ω (rotations (initialWeight k t))).R.append
        (f.banks ω (rotations (initialWeight k t))).E).bySupport.hermitianPart := by
    refine ⟨y,?_,?_⟩
    · change y.D = (z.D.append b.D).bySupport at dy
      simpa only [hD,canonicalEq] using dy
    · change y.X = (b.R.append b.E).bySupport.hermitianPart at xy
      simpa only [canonicalEq] using xy
  rw [← exponent_succ,← initialWeight_succ,dNext,rNext,← transportLoss_succ] at before
  exact before

end ImbrieModel.Multiscale.LogPower.Family
