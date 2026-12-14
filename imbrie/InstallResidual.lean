import imbrie.ScaleOne
import imbrie.ext.bounded_mbl.DiagonalResponse

/-! # Installing the ordinary residual diagonal after the first physical repair -/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone Matrix MeasureTheory BoundedMBL
open BoundedMBL.Multiscale
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale

variable {L : ℕ} {ι : Type} [Fintype ι]

/-- Absorb the real diagonal of the ordinary interaction into the labeled energy. -/
def residualInstalledEnergy (E : ImbrieModel.Disorder → Config L → ℝ)
    (G : ImbrieModel.Disorder → Interaction L ι) (ω : ImbrieModel.Disorder) (s : Config L) : ℝ :=
  E ω s + ((G ω).total s s).re

theorem residualInstalled_form (E : ImbrieModel.Disorder → Config L → ℝ)
    (G : ImbrieModel.Disorder → Interaction L ι) (ω : ImbrieModel.Disorder) (A : Op L) :
    diagonal (fun s => (E ω s : ℂ)) + A + (G ω).total =
      diagonal (fun s => (residualInstalledEnergy E G ω s : ℂ)) + A + (G ω).offPart.total := by
  have eq : diagonal (fun s => (residualInstalledEnergy E G ω s : ℂ)) =
      diagonal (fun s => (E ω s : ℂ)) + realDiag (G ω).total := by
    ext s u
    by_cases h : s = u
    · subst u
      simp [realDiag, residualInstalledEnergy]
    · simp [diagonal_apply_ne _ h, realDiag]
  rw [eq, Interaction.offPart_total]
  abel

theorem measurable_residualInstalledEnergy (E : ImbrieModel.Disorder → Config L → ℝ)
    (G : ImbrieModel.Disorder → Interaction L ι)
    (mE : ∀ s, Measurable (fun ω => E ω s))
    (mG : ∀ j s, Measurable (fun ω => (G ω).term j s s)) (s : Config L) :
    Measurable (fun ω => residualInstalledEnergy E G ω s) := by
  have m : Measurable (fun ω => (G ω).total s s) := by
    simp only [Interaction.total, Matrix.sum_apply]
    exact Finset.measurable_sum _ (fun j _ => mG j s)
  exact (mE s).add (Complex.measurable_re.comp m)

/-- Reassemble the first repaired class with the ordinary interaction's real
diagonal installed. The frame, active and paid components, and the frame
certificate are preserved. Interval extraction costs a factor of two after
the factor of two for subtracting the real diagonal. -/
theorem firstClass_of_repair_install_matching_residual (P : DisorderLaw) (γ t ε : ℝ) (p : Prices t)
    (o : ℤ) (L : ℕ) (ht : 0 ≤ t) (weight : p.κ 1*t ≤ t/40) (b : ℝ)
    (strength : 4*b ≤ p.strength 1)
    (E : ImbrieModel.Disorder → Config L → ℝ)
    (installed : ImbrieModel.Disorder → Config L → ℝ)
    (mE : ∀ s, Measurable (fun ω => installed ω s))
    (response : GapResponse o (firstCollarComponents ε o L) installed (p.slope 1))
    (hull : ∀ i : Fin L, ∀ m, law P {ω | ∃ I ∈ firstCollarComponents ε o L ω,
      NearHull i I ∧ m ≤ I.card} ≤ hullPrice p m)
    (frameOK : ImbrieModel.Disorder → Frame L → Prop)
    (physical : ∀ᵐ ω ∂law P, ∃ (V : Frame L) (G : Interaction L (FirstIndex L)),
      frameOK ω V ∧ inEigenbasis V (boxHam γ ω o L) =
        diagonal (fun s => (E ω s : ℂ)) + (waiting γ ε o ω L).total + G.total ∧
      G.Intervals ∧ G.Bounded (t/40) b ∧
      (∀ s, installed ω s = E ω s + (G.total s s).re) ∧
      ∀ i a r, ClearAt (firstCollarComponents ε o L ω) i r →
        tail V i a r ≤ p.exteriorFactor * Real.exp (-p.exteriorRate*t*r)) :
    ∃ x : ScaleClass P γ t p o L 1,
      x.energy = installed ∧ x.paid = firstCollarComponents ε o L ∧
      x.active = x.paid ∧ ∀ᵐ ω ∂law P, frameOK ω (x.U ω) := by
  have strength' : 2*(2*b) ≤ p.strength 1 := by nlinarith only [strength]
  apply firstClass_of_repair_with_energy_and_frame P γ t ε p o L ht weight (2*b) strength'
    installed mE response hull frameOK
  filter_upwards [physical] with ω h
  obtain ⟨V,G,ok,form,gi,gb,energy,tailBound⟩ := h
  have eq : installed ω = residualInstalledEnergy E (fun _ => G) ω := funext energy
  refine ⟨V,G.offPart,ok,?_,(G.part_intervals gi).2,G.offPart_bound gb,tailBound⟩
  rw [eq]
  exact form.trans (residualInstalled_form E (fun _ => G) ω _)

/-- Specialization when the ordinary residual is a fixed family. -/
theorem firstClass_of_repair_install_residual (P : DisorderLaw) (γ t ε : ℝ) (p : Prices t)
    (o : ℤ) (L : ℕ) (ht : 0 ≤ t) (weight : p.κ 1*t ≤ t/40) (b : ℝ)
    (strength : 4*b ≤ p.strength 1)
    (E : ImbrieModel.Disorder → Config L → ℝ)
    (G : ImbrieModel.Disorder → Interaction L (FirstIndex L))
    (mE : ∀ s, Measurable (fun ω => residualInstalledEnergy E G ω s))
    (response : GapResponse o (firstCollarComponents ε o L)
      (residualInstalledEnergy E G) (p.slope 1))
    (hull : ∀ i : Fin L, ∀ m, law P {ω | ∃ I ∈ firstCollarComponents ε o L ω,
      NearHull i I ∧ m ≤ I.card} ≤ hullPrice p m)
    (frameOK : ImbrieModel.Disorder → Frame L → Prop)
    (physical : ∀ᵐ ω ∂law P, ∃ V : Frame L,
      frameOK ω V ∧ inEigenbasis V (boxHam γ ω o L) =
        diagonal (fun s => (E ω s : ℂ)) + (waiting γ ε o ω L).total + (G ω).total ∧
      (G ω).Intervals ∧ (G ω).Bounded (t/40) b ∧
      ∀ i a r, ClearAt (firstCollarComponents ε o L ω) i r →
        tail V i a r ≤ p.exteriorFactor * Real.exp (-p.exteriorRate*t*r)) :
    ∃ x : ScaleClass P γ t p o L 1,
      x.energy = residualInstalledEnergy E G ∧ x.paid = firstCollarComponents ε o L ∧
      x.active = x.paid ∧ ∀ᵐ ω ∂law P, frameOK ω (x.U ω) := by
  apply firstClass_of_repair_install_matching_residual P γ t ε p o L ht weight b strength
    E (residualInstalledEnergy E G) mE response hull frameOK
  filter_upwards [physical] with ω h
  obtain ⟨V,ok,form,gi,gb,tailBound⟩ := h
  exact ⟨V,G ω,ok,form,gi,gb,fun _ => rfl,tailBound⟩

end ImbrieModel.Multiscale
