import imbrie.LogPowerFamilySeed
import imbrie.FullVolumeHistory

/-! # A responsive installed reference and its exact physical remainder -/
noncomputable section
open MBL Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator ENNReal
namespace ImbrieModel.Multiscale.FullVolume
open LogPower FiniteOrder LogPowerHull LogCubedEpochRates LogCubedEpochFootprint

/-- Common mass and field-response allowance for the installed diagonal and the source secant. -/
def allowance (t : ℝ) (k : ℕ) : ℝ := (2:ℝ)^k*Real.exp (-t/8)

/-- The diagonal and incoming source are canonical functions on all field
fibers. The old reserve is carried by the same physical state. -/
structure Family (P : DisorderLaw) (γ t : ℝ) (o : ℤ) (L k : ℕ) where
  history : History P o L
  spatial : FullSpatial t k history
  oldPad : ℕ
  bankRadius : ℕ
  reserveFits : fullInheritedReserve t k ≤ oldPad
  padFits : oldPad ≤ fullSpatialSize t k
  readFits : bankRadius+fullInheritedCollar t k+1 ≤ fullSpatialSize t k
  D : Disorder → Interaction L (Region L)
  X : Disorder → Interaction L (Region L)
  dIndex : ∀ ω, (D ω).region = id
  xIndex : ∀ ω, (X ω).region = id
  dReads : Reads o bankRadius D
  xReads : Reads o bankRadius X
  weight_nonneg : 0 ≤ fullWeight t k
  dMass : ∀ ω, (D ω).Bounded (fullWeight t k) (allowance t k)
  dResponse : BankResponse o (history.certificate.pad oldPad).paid D (fullWeight t k) (allowance t k)
  xResponse : BankResponse o (history.certificate.pad oldPad).paid X (fullWeight t k) (allowance t k)
  reserve : Disorder → Interaction L (Region L)
  reserveMass : ∀ ω, (reserve ω).Bounded (fullWeight t k) (2*allowance t k)
  reserveResponse : BankResponse o (history.certificate.pad oldPad).paid reserve (fullWeight t k) (2*allowance t k)
  physicalWithReserve : ∀ ω, ∃ z : LogPower.State γ t o (clipTransverse ω) L (fullExponent t k) (fullWeight t k)
      (fullInheritedCollar t k) (fullInheritedReserve t k) (history.certificate.mask ω) (transportLoss k),
    z.D = D ω ∧ z.X = X ω ∧ z.P = reserve ω

namespace Family
variable {P : DisorderLaw} {γ t : ℝ} {o : ℤ} {L k : ℕ}

theorem physical (f : Family P γ t o L k) (ω : Disorder) :
    ∃ z : LogPower.State γ t o (clipTransverse ω) L (fullExponent t k) (fullWeight t k)
      (fullInheritedCollar t k) (fullInheritedReserve t k) (f.history.certificate.mask ω) (transportLoss k),
      z.D = f.D ω ∧ z.X = f.X ω := by
  obtain ⟨z,hd,hx,_⟩ := f.physicalWithReserve ω
  exact ⟨z,hd,hx⟩

def reference (f : Family P γ t o L k) : InstalledReference o L where
  energy := fun ω s => bareEnergy ω o s+(f.D ω).energy s
  paid := (f.history.certificate.pad f.oldPad).paid
  collar := fullInheritedCollar t k
  slope := 2*allowance t k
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
    simpa only [zero_add] using f.dResponse.install_gap f.weight_nonneg bare (fun _ _ h => h)

theorem gapReads (f : Family P γ t o L k) :
    GapReads f.reference (f.bankRadius+fullInheritedCollar t k+1) := by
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

theorem certificates (f : Family P γ t o L k) (ν0 : 0 ≤ fullWeight t k) :
    let H := fun ω => FiniteOrderSettlement.paid (fullInheritedReserve t k) (fullInheritedCollar t k)
      (f.history.certificate.mask ω)
    ∀ᵐ ω ∂law P, ∃ U V, FrozenEpoch.TerminalCertificate γ (Real.exp (-fullExponent t k)) o ω (H ω) U V := by
  intro H
  filter_upwards [clipTransverse_ae P] with ω rep
  obtain ⟨z,_,_⟩ := f.physical ω
  obtain ⟨V,cert⟩ := state_certificate z ν0
  exact ⟨z.U,V,by simpa only [rep,H] using cert⟩

end Family
end ImbrieModel.Multiscale.FullVolume
