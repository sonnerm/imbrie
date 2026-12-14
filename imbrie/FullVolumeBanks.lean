import imbrie.FullVolumeFamily
import imbrie.FullVolumeGenerator
import imbrie.FullVolumeRotation

/-! # The physical banks of one full-schedule epoch -/
noncomputable section
open MBL MBL.LightCone Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FullVolume.Family
open LogPower FrozenEpoch FiniteOrder Interaction
variable {L k : ℕ} {P : DisorderLaw} {γ t : ℝ} {o : ℤ}
variable (f : Family P γ t o L k)

def old := f.history.certificate.pad f.oldPad

def selected (ω : Disorder) := accepted (f.reference.energy ω) (fullGap t k) f.reference.collar
  (f.old.mask ω) ((f.X ω).short (fullWindow t k)).offPart

def rotationBank (ω : Disorder) := inverseBank (f.reference.energy ω)
  (nearEnergy ω o (f.D ω) (fullCutRadius t k)) (fullGap t k) f.reference.collar
  (fullCutRadius t k) (fullWindow t k) (f.old.mask ω) (f.D ω) (f.X ω) (f.xIndex ω)

def outgoingD (ω : Disorder) := ((f.D ω).append ((f.X ω).short (fullWindow t k)).diagPart).bySupport

def rejected (ω : Disorder) := deferred (f.reference.energy ω) (fullGap t k) f.reference.collar
  (f.old.mask ω) ((f.X ω).short (fullWindow t k)).offPart

def outgoingReserve (ω : Disorder) := ((f.reserve ω).append (f.rejected ω)).bySupport

def outgoingX (ω : Disorder) := nextSource (f.rotationBank ω) (f.X ω) (f.selected ω) (fullWindow t k)

theorem source_mass (ω : Disorder) : (f.X ω).Bounded (fullWeight t k) (Real.exp (-fullExponent t k)) := by
  obtain ⟨z,_,hx⟩ := f.physical ω
  exact hx ▸ z.sourceMass

theorem source_ints (ω : Disorder) : (f.X ω).Intervals := by
  obtain ⟨z,_,hx⟩ := f.physical ω
  exact hx ▸ z.sourceIntervals

theorem source_herm (ω : Disorder) (j) : ((f.X ω).term j).IsHermitian := by
  obtain ⟨z,_,hx⟩ := f.physical ω
  exact hx ▸ z.sourceHerm j

theorem selected_mass (ω : Disorder) : (f.selected ω).Bounded (fullWeight t k) (2*Real.exp (-fullExponent t k)) :=
  bounded_select _ (((f.X ω).short (fullWindow t k)).offPart_bound (bounded_select _ (f.source_mass ω)))

theorem trial_sources_response {paid : Disorder → Hulls L} {R : ℕ}
    (fib : TrialFiber f.reference paid f.old.mask (fullGap t k) (fullWindow t k) R) :
    BankResponse o paid f.selected (fullWeight t k) (2*allowance t k) ∧
    BankResponse o paid f.rejected (fullWeight t k) (2*allowance t k) := by
  let Y := fun ω => (f.X ω).short (fullWindow t k)
  have trials := trial_response fib (Real.exp_pos _) Y f.xIndex
    (fun ω _ _ => intervals_select (f.source_ints ω) _) (fun ω _ _ S nz => show S.card ≤ fullWindow t k from by
      by_contra! big
      exact nz (by simp [Y,Interaction.short,select,f.xIndex,not_lt_of_ge big.le]))
    f.weight_nonneg le_rfl (Real.exp_pos _).le
    (fun ω _ _ => bounded_select _ (f.source_mass ω)) ((f.xResponse.enlarge_paid fib.clear_ref).short _)
  exact ⟨trials.1,trials.2.1⟩

theorem selected_response {paid : Disorder → Hulls L} {R : ℕ}
    (fib : TrialFiber f.reference paid f.old.mask (fullGap t k) (fullWindow t k) R) :
    BankResponse o paid f.selected (fullWeight t k) (2*allowance t k) :=
  (f.trial_sources_response fib).1

end ImbrieModel.Multiscale.FullVolume.Family
