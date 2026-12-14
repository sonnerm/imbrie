import imbrie.FrozenEpochResponseRun
import imbrie.LogPowerFamilyPhysical

/-! # Responsive banks represented by the scheduled physical epoch -/

noncomputable section
open MBL BoundedMBL BoundedMBL.Multiscale
open scoped Classical

namespace ImbrieModel.Multiscale.LogPower.Family

open LogCubedEpochRates FrozenEpoch

variable {P : DisorderLaw} {γ t sd sx : ℝ} {o : ℤ} {L k radius : ℕ}
  {paid : Disorder → Hulls L} {marks : Disorder → Region L}

/-- Field response for every prefix of the actual scheduled physical epoch,
on the same canonical banks carried to the next reference. -/
theorem epoch_response (f : Family P γ t o L k sd sx)
    (room : Room (exponent k t) (initialWeight k t) f.reference.collar)
    (warm : 1024 ≤ initialWeight k t)
    (small : ∀ j < rotations (initialWeight k t),
      2*generatorMass (exponent k t) j ≤ 1/((transportSlots k (initialWeight k t):ℝ)+1))
    (fiber : TrialFiber f.reference paid (f.history.certificate.pad f.oldPad).mask
      (gapFloor (exponent k t)) (width (exponent k t)) radius)
    (rmin : Real.exp (-exponent k t/8) ≤ sx) (rmax : sx ≤ 1)
    (radiusBound : 4+16*(2*(radius:ℝ)+1) ≤ Real.exp (exponent k t/16))
    (cover : ∀ ω, Covers (f.reference.energy ω) (gapFloor (exponent k t)) f.reference.collar
      (width (exponent k t)) ((f.history.certificate.pad f.oldPad).mask ω) (marks ω))
    (j : ℕ) (depth : j ≤ rotations (initialWeight k t)) :
    Banks.Response o paid (initialWeight k t) j sx (fun ω => f.banks ω j) := by
  refine Banks.response_run room warm fiber rmin rmax radiusBound
    (f.xResponse.enlarge_paid fiber.clear_ref) ?_ j depth
  intro l limit ω i clear
  obtain ⟨_,_,_,_,h,rep⟩ := f.banks_reached room small ω (cover ω) l limit
  exact rep.sizes h

end ImbrieModel.Multiscale.LogPower.Family
