import imbrie.LogPowerReads
import imbrie.LogPowerStateRates
import imbrie.LogPowerStateTerminal
import imbrie.LogPowerHullSchedule
import imbrie.TransverseRepresentative

/-! # A responsive installed reference and its exact physical remainder -/
noncomputable section
open MBL Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator ENNReal
namespace ImbrieModel.Multiscale.LogPower
open FiniteOrder LogPowerHull LogCubedEpochRates LogCubedEpochFootprint

/-- The diagonal and incoming source are canonical functions on all field
fibers. The old reserve is carried by the same physical state. -/
structure Family (P : DisorderLaw) (γ t : ℝ) (o : ℤ) (L k : ℕ) (sd sx : ℝ) where
  history : History P o L
  spatial : Spatial t k history
  oldPad : ℕ
  bankRadius : ℕ
  reserveFits : inheritedReserve t k ≤ oldPad
  padFits : oldPad ≤ spatialSize t k
  readFits : bankRadius+inheritedCollar t k+1 ≤ spatialSize t k
  D : Disorder → Interaction L (Region L)
  X : Disorder → Interaction L (Region L)
  dIndex : ∀ ω, (D ω).region = id
  xIndex : ∀ ω, (X ω).region = id
  dReads : Reads o bankRadius D
  xReads : Reads o bankRadius X
  dResponse : BankResponse o (history.certificate.pad oldPad).paid D 0 sd
  xResponse : BankResponse o (history.certificate.pad oldPad).paid X (initialWeight k t) sx
  physical : ∀ ω, ∃ z : LogPower.State γ t o (clipTransverse ω) L (exponent k t) (initialWeight k t)
      (inheritedCollar t k) (inheritedReserve t k) (history.certificate.mask ω) (transportLoss k),
    z.D = D ω ∧ z.X = X ω

namespace Family
variable {P : DisorderLaw} {γ t sd sx : ℝ} {o : ℤ} {L k : ℕ}

def reference (f : Family P γ t o L k sd sx) : InstalledReference o L where
  energy := fun ω s => bareEnergy ω o s+(f.D ω).energy s
  paid := (f.history.certificate.pad f.oldPad).paid
  collar := inheritedCollar t k
  slope := 2*sd
  measurable_energy := by
    intro s
    have bare : Measurable fun ω : Disorder => bareEnergy ω o s := by unfold bareEnergy field bond; fun_prop
    exact bare.add (f.dResponse.measurable_energy s)
  local_gaps := by
    intro ω F
    obtain ⟨z,hd,_⟩ := f.physical ω
    have eq : z.energy = fun s => bareEnergy ω o s+(f.D ω).energy s := by
      funext s
      simp only [LogPower.State.energy,hd,clipTransverse_bare]
    rw [← eq]
    exact z.local_gaps F
  response := by
    have bare : GapResponse o (f.history.certificate.pad f.oldPad).paid (fun ω s => bareEnergy ω o s) 0 := by
      intro ω s u i ne x y
      simp
    simpa only [zero_add] using f.dResponse.install_gap le_rfl bare (fun _ _ h => h)

theorem gapReads (f : Family P γ t o L k sd sx) :
    GapReads f.reference (f.bankRadius+inheritedCollar t k+1) := by
  intro S ω ω' eq s u same
  have bare := bare_gap_congr (eq.mono le_rfl (by omega)) s u same
  have d := f.dReads.energy_gap f.dIndex (fun ω => by
    obtain ⟨z,hd,_⟩ := f.physical ω
    exact hd ▸ z.diagIntervals) (fun ω T nz => by
      obtain ⟨z,hd,_⟩ := f.physical ω
      have short := z.diagWidth T (hd.symm ▸ nz)
      simpa only [hd,f.dIndex,id_eq] using short) (eq.mono le_rfl (by omega)) s u same
  change bareEnergy ω o s+(f.D ω).energy s-(bareEnergy ω o u+(f.D ω).energy u) = _
  change _ = bareEnergy ω' o s+(f.D ω').energy s-(bareEnergy ω' o u+(f.D ω').energy u)
  linarith only [bare,d]

theorem certificates (f : Family P γ t o L k sd sx) (ν0 : 0 ≤ initialWeight k t) :
    let H := fun ω => FiniteOrderSettlement.paid (inheritedReserve t k) (inheritedCollar t k)
      (f.history.certificate.mask ω)
    ∀ᵐ ω ∂law P, ∃ U V, FrozenEpoch.TerminalCertificate γ (Real.exp (-exponent k t)) o ω (H ω) U V := by
  intro H
  filter_upwards [clipTransverse_ae P] with ω rep
  obtain ⟨z,_,_⟩ := f.physical ω
  obtain ⟨V,cert⟩ := state_certificate z ν0
  exact ⟨z.U,V,by simpa only [rep,H] using cert⟩

end Family
end ImbrieModel.Multiscale.LogPower
