import imbrie.FullVolumeInverse
import imbrie.FullVolumeResponseCutoff
import imbrie.FrozenEpochTrial

/-! # Joining the local inverse banks for a physical frozen-reference trial -/
noncomputable section
open MBL MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FullVolume
open FrozenEpoch Interaction FullVolumeInverse

variable {L : ℕ}

/-- Long diagonal terms disjoint from the flipped sites cancel out of every eligible gap. -/
def farBank (D : Interaction L (Region L)) (r : ℕ) (F : Region L) :=
  FullVolumeResponse.touching (D.long r) F

def nearEnergy (ω : Disorder) (o : ℤ) (D : Interaction L (Region L)) (r : ℕ) (s : Config L) :=
  bareEnergy ω o s + (D.short r).energy s

/-- The rejection selector acts on the numerator. Thus even rejected
terms have a canonical bank (all its coefficients vanish). -/
def coreBank (e near : Config L → ℝ) (g : ℝ) (d r W : ℕ) (old : Region L)
    (D X : Interaction L (Region L)) (idx : X.region = id) (F : Region L) :=
  let V := accepted e g d old (X.short W).offPart
  bank (farBank D r F) (pad r F) near (V.term F) (by
    apply (V.supported F).mono
    change X.region F ⊆ pad r F
    rw [idx]
    exact fun i hi => Finset.mem_biUnion.mpr ⟨i,hi,by simp [ball]⟩)

def inverseBank (e near : Config L → ℝ) (g : ℝ) (d r W : ℕ) (old : Region L)
    (D X : Interaction L (Region L)) (idx : X.region = id) : Interaction L (Region L × Region L) where
  region j := j.2
  term j := (coreBank e near g d r W old D X idx j.1).term j.2
  supported j := (coreBank e near g d r W old D X idx j.1).supported j.2

theorem inverseBank_total (e near : Config L → ℝ) (g : ℝ) (d r W : ℕ) (old : Region L)
    (D X : Interaction L (Region L)) (idx : X.region = id) :
    (inverseBank e near g d r W old D X idx).total = ∑ F, (coreBank e near g d r W old D X idx F).total := by
  simp only [Interaction.total,Fintype.sum_prod_type,inverseBank]

end ImbrieModel.Multiscale.FullVolume
