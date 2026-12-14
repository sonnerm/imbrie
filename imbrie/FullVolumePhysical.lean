import imbrie.FullVolumeBanks
import imbrie.FullVolumeGeneratorBound
import imbrie.FullVolumeScalarFees

/-! # Physical reach of one epoch of the full-volume schedule -/

noncomputable section
open MBL Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FullVolume.Family

open LogPower LogPowerHull FrozenEpoch FiniteOrder

variable {L k : ℕ} {P : DisorderLaw} {γ t : ℝ} {o : ℤ}

private theorem inverseBank_reindex {e near : Config L → ℝ} {g : ℝ} {d r W : ℕ} {old : Region L}
    {D D' X X' : Interaction L (Region L)} (hd : D = D') (hx : X = X')
    (idx : X.region = id) (idx' : X'.region = id) :
    inverseBank e near g d r W old D X idx = inverseBank e near g d r W old D' X' idx' := by
  cases hd
  cases hx
  rfl

theorem physical_energy (f : Family P γ t o L k) (ω : Disorder)
    (z : LogPower.State γ t o (clipTransverse ω) L (fullExponent t k) (fullWeight t k)
      (fullInheritedCollar t k) (fullInheritedReserve t k) (f.history.certificate.mask ω) (transportLoss k))
    (hd : z.D = f.D ω) : z.energy = f.reference.energy ω := by
  funext s
  simp only [LogPower.State.energy,reference,hd,clipTransverse_bare]

/-- The canonical bank agrees with the exact installed-energy generator in
the reached state, and fits the scheduled middle weight. -/
theorem rotation_controlled (f : Family P γ t o L k)
    (ht : 10000000 ≤ Real.sqrt t) (hj : k < fullDepth t) (ω : Disorder) :
    ∃ z : LogPower.State γ t o (clipTransverse ω) L (fullExponent t k) (fullWeight t k)
        (fullInheritedCollar t k) (fullInheritedReserve t k) (f.history.certificate.mask ω) (transportLoss k),
      z.D = f.D ω ∧ z.X = f.X ω ∧ z.P = f.reserve ω ∧
      (f.rotationBank ω).total = (generator z.energy (fullGap t k) (fullInheritedCollar t k)
        (f.old.mask ω) (z.X.short (fullWindow t k)).offPart z.local_gaps).total ∧
      (f.rotationBank ω).Intervals ∧
      (f.rotationBank ω).Bounded (fullMiddleWeight t k) (fullGeneratorMass t k) := by
  obtain ⟨z,hd,hx,hp⟩ := f.physicalWithReserve ω
  have energy := f.physical_energy ω z hd
  let g := fullGap t k
  let r := fullCutRadius t k
  let d := fullInheritedCollar t k
  let W := fullWindow t k
  let v := fullMiddleWeight t k
  let μ := fullWeight t k
  let b := allowance t k
  have hg : 0 < g := Real.exp_pos _
  have room := full_rotation_room ht hj
  have idx : z.X.region = id := hx.symm ▸ f.xIndex ω
  have bd : z.D.Bounded μ b := hd.symm ▸ f.dMass ω
  have b0 : 0 ≤ b := by unfold b allowance; positivity
  have smaller : 4/g ≤ 18/nearFloor t k := by
    unfold nearFloor
    change 4/g ≤ 18/(g/2)
    rw [show 18/(g/2) = 36/g by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hg.le
  have small : 2*(4/g)*(W:ℝ)*Real.exp (-(μ-v)*r)*b ≤ 1/2 := by
    have pay := mul_le_mul_of_nonneg_left smaller
      (show 0 ≤ 2*inverseFarMass t k from by positivity [inverseFarMass_pos ht hj.le])
    have fee := pay.trans (inverse_far_small ht hj.le)
    unfold inverseFarMass at fee
    convert fee using 1
    dsimp only [g,W,μ,v,r,b]
    ring
  have controlled := inverseBank_controlled (g:=g) (old:=f.old.mask ω) (W:=W) z idx
    (fullCutRadius_two ht k) (by linarith only [room.warm,room.loss] : 0 ≤ v)
    room.middle hg bd b0 small
  have nearEq : nearEnergy (clipTransverse ω) o z.D r = nearEnergy ω o (f.D ω) r := by
    funext s
    simp only [nearEnergy,hd,clipTransverse_bare]
  have bankEq : inverseBank z.energy (nearEnergy (clipTransverse ω) o z.D r) g d r W
      (f.old.mask ω) z.D z.X idx = f.rotationBank ω := by
    rw [energy,nearEq]
    exact inverseBank_reindex hd hx idx (f.xIndex ω)
  have rate : (2*(max r d:ℕ)+1)*Real.exp (2*v*r)*(8/g)*(2*Real.exp (-fullExponent t k))
      ≤ fullGeneratorMass t k := by
    have reciprocal : 8/g ≤ 8/nearFloor t k := by
      unfold nearFloor
      change 8/g ≤ 8/(g/2)
      rw [show 8/(g/2) = 16/g by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hg.le
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left reciprocal (by positivity))
      (by positivity)).trans ?_
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
      inverse_nominal_price ht hj.le (fullInheritedCollar_le_window ht k)
  change (inverseBank z.energy (nearEnergy (clipTransverse ω) o z.D r) g d r W
      (f.old.mask ω) z.D z.X idx).total = _ ∧ _ ∧ _ at controlled
  rw [bankEq] at controlled
  exact ⟨z,hd,hx,hp,controlled.1,controlled.2.1,fun i => (controlled.2.2 i).trans rate⟩

theorem rotation_mass (f : Family P γ t o L k)
    (ht : 10000000 ≤ Real.sqrt t) (hj : k < fullDepth t) (ω : Disorder) :
    (f.rotationBank ω).Bounded (fullMiddleWeight t k) (fullGeneratorMass t k) := by
  obtain ⟨_,_,_,_,_,_,bounded⟩ := f.rotation_controlled ht hj ω
  exact bounded

/-- The next physical state uses exactly the canonical diagonal and source.
The inherited reserve and newly deferred terms are covered by the grown history. -/
theorem advance_physical (f : Family P γ t o L k)
    (ht : 10000000 ≤ Real.sqrt t) (hj : k < fullDepth t) (H : History P o L)
    (grow : ∀ ω, f.history.certificate.mask ω ⊆ H.certificate.mask ω)
    (cover : ∀ ω, Covers (f.reference.energy ω) (fullGap t k) f.reference.collar
      (fullWindow t k) (f.old.mask ω) (H.certificate.mask ω)) :
    ∀ ω, ∃ y : LogPower.State γ t o (clipTransverse ω) L (fullExponent t (k+1)) (fullWeight t (k+1))
        (fullInheritedCollar t (k+1)) (fullInheritedReserve t (k+1)) (H.certificate.mask ω) (transportLoss (k+1)),
      y.D = f.outgoingD ω ∧ y.X = f.outgoingX ω ∧ y.P = f.outgoingReserve ω := by
  intro ω
  obtain ⟨z,hd,hx,hp,same,ints,bd⟩ := f.rotation_controlled ht hj ω
  have energy := f.physical_energy ω z hd
  have reachedCover : Covers z.energy (fullGap t k) (fullInheritedCollar t k) (fullWindow t k)
      (f.old.mask ω) (H.certificate.mask ω) := by
    rw [energy]
    exact cover ω
  have room := full_rotation_room ht hj
  obtain ⟨y,dy,xy,py,_⟩ := rotate z (fullGap t k) (Real.exp_pos _) (f.rotationBank ω) same ints bd
    (z.reserve_inside_padding f.reserveFits) (grow ω) reachedCover room.middle room.warm room.loss
    (Real.exp_pos _).le room.slots room.half room.price
  have next : ∃ y : LogPower.State γ t o (clipTransverse ω) L (fullExponent t (k+1)) (fullWeight t (k+1))
      (max (fullInheritedCollar t k) (fullWindow t k)) (max (fullInheritedReserve t k) (fullWindow t k))
      (H.certificate.mask ω) (transportLoss (k+1)),
      y.D = f.outgoingD ω ∧ y.X = f.outgoingX ω ∧ y.P = f.outgoingReserve ω := by
    refine ⟨y,?_,?_,?_⟩
    · simpa only [outgoingD,hd,hx] using dy
    · have collar : f.reference.collar = fullInheritedCollar t k := rfl
      simpa only [outgoingX,selected,hx,energy,collar] using xy
    · have collar : f.reference.collar = fullInheritedCollar t k := rfl
      simpa only [outgoingReserve,rejected,hx,hp,energy,collar] using py
  rw [fullInheritedCollar_succ ht,fullInheritedReserve_succ ht] at next
  exact next

end ImbrieModel.Multiscale.FullVolume.Family
