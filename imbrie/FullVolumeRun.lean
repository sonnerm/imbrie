import imbrie.FullVolumeSeed
import imbrie.FullVolumePhysical
import imbrie.FullVolumeResponseFamily
import imbrie.FullVolumeHandoff
import imbrie.LogPowerHullFiber

/-! # The full finite-horizon family at every scheduled depth -/
noncomputable section
open MBL Matrix MeasureTheory Filter BoundedMBL BoundedMBL.Multiscale
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FullVolume
open LogPower LogPowerHull FrozenEpoch FiniteOrder
variable {P : DisorderLaw} {t γ : ℝ} {k L : ℕ} {o : ℤ}

/-- Install the diagonal, retain all discarded terms in the new source, and
pay the new rejected windows on the same mixed-generation history. -/
theorem family_step (ht : 10000000 ≤ Real.sqrt t) (hj : k < fullDepth t)
    (overhead : 4+16*(2*(fullSpatialSize t k:ℝ)+1) ≤ Real.exp (fullExponent t k/16))
    (price : ∀ d : ℕ, d ≤ 2*fullWindow t k →
      (4:ℝ≥0∞)^(fullWindow t k+2*d)*((2*(P.densityBound:ℝ≥0∞))*ENNReal.ofReal (fullGap t k)) ≤
        ENNReal.ofReal (Real.exp (-t/16)))
    (f : Family P γ t o L k) : Nonempty (Family P γ t o L (k+1)) := by
  let W := fullWindow t k
  let b := fullResponsePadding t k
  let ref := f.reference
  have sd0 : 0 ≤ ref.slope := by change 0 ≤ 2*allowance t k; unfold allowance; positivity
  have sd1 : ref.slope ≤ 1 := by change 2*allowance t k ≤ 1; linarith only [(allowance_room ht hj.le).2]
  have reads : GapReads ref f.radius := f.gapReads
  have fit : f.radius ≤ fullSpatialSize t k := f.readFits
  have dFit : ref.collar ≤ fullSpatialSize t k := by
    change fullInheritedCollar t k ≤ _
    change f.bankRadius+fullInheritedCollar t k+1 ≤ _ at fit
    omega
  have meas : ∀ i, MeasurableSet {ω | Clear (ref.paid ω) i} := f.old.measurable_clear
  have off := off_old_of_paid_ae ref f.old (Eventually.of_forall (fun _ => rfl))
  let H := nextHistory f.history f.oldPad ref W f.radius (fullGap t k) reads sd1 meas off
  obtain ⟨_,payGap,payOld,bNext⟩ := full_response_padding t k f.history f.spatial f.padFits fit
  have fib : TrialFiber ref (H.certificate.pad b).paid f.old.mask (fullGap t k) W f.radius :=
    nextHistory_trialFiber f.history f.oldPad ref W f.radius b _ payGap payOld reads sd0 sd1 meas rfl
  have grow (ω) : f.history.certificate.mask ω ⊆ H.certificate.mask ω := f.history.old_subset_next _ _ ω
  have cover (ω) : Covers (ref.energy ω) (fullGap t k) ref.collar W (f.old.mask ω) (H.certificate.mask ω) :=
    nextHistory_covers f.history f.oldPad ref W f.radius _ reads sd1 meas off ω
  have centers : 2*(f.radius:ℝ)+1 ≤ Real.exp (fullExponent t k/16) := by
    have cmp : (f.radius:ℝ) ≤ fullSpatialSize t k := by exact_mod_cast fit
    linarith only [cmp,overhead,Nat.cast_nonneg (α:=ℝ) (fullSpatialSize t k)]
  have gen := f.rotation_response ht hj fib centers
  obtain ⟨dr,xr⟩ := f.outgoing_response ht hj fib (f.rotation_mass ht hj) gen
  have reserveResp : BankResponse o (H.certificate.pad b).paid f.outgoingReserve
      (fullWeight t (k+1)) (2*allowance t (k+1)) := by
    have step := full_rotation_room ht hj
    have res := (((f.reserveResponse.enlarge_paid fib.clear_ref).append
      (f.trial_sources_response fib).2).weaken_weight (step.loss.le.trans step.middle)).bySupport
    rw [allowance_succ,show 2*(2*allowance t k) = 2*allowance t k+2*allowance t k by ring]
    exact res
  have coords := f.history.radius_le _ _ f.spatial.radius f.spatial.padding
  have bankFit : f.bankRadius ≤ b := by dsimp only [Family.radius] at fit; dsimp only [b,fullResponsePadding]; omega
  have gapFit : f.radius ≤ b := by dsimp only [b,fullResponsePadding]; omega
  have maskFit : ref.collar+f.old.radius ≤ b := by
    change ref.collar+(f.history.certificate.radius+f.oldPad) ≤ 4*(fullSpatialSize t k+W)
    have hp := f.padFits
    omega
  obtain ⟨dc,xc⟩ := f.outgoing_reads b bankFit gapFit maskFit
  have dW : ref.collar ≤ W := (full_schedule_room ht hj.le).inherited
  have geo := full_spatial_advance t k f.history f.spatial f.oldPad ref f.radius f.padFits dFit fit
    reads sd1 meas off (price _ (by omega))
  have warm := (full_rotation_room ht hj).warm
  refine ⟨⟨H,geo,b,b,?_,bNext,?_,f.outgoingD,f.outgoingX,fun _ => rfl,fun _ => rfl,dc,xc,
    by linarith only [warm],f.outgoing_mass ht hj,dr,xr,f.outgoingReserve,f.outgoing_reserve_mass ht hj,reserveResp,f.advance_physical ht hj H grow cover⟩⟩
  · change W ≤ 4*(fullSpatialSize t k+W)
    omega
  · change 4*(fullSpatialSize t k+W)+W+1 ≤ 16*(fullSpatialSize t k+W)
    have two := two_le_fullSpatialSize t k
    omega

/-- One threshold in the coupling works through the entire depth and for every box. -/
theorem eventually_families (P : DisorderLaw) : ∀ᶠ t : ℝ in atTop, ∀ γ : ℝ, |γ| = Real.exp (-t) →
    ∀ (o : ℤ) (L : ℕ) (k : ℕ), k ≤ fullDepth t → Nonempty (Family P γ t o L k) := by
  filter_upwards [eventually_seed P,eventually_full_spatial_room,eventually_full_window_price P,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (10000000:ℝ)] with t seed spatial fresh ht
  intro γ size o L k hk
  induction k with
  | zero => exact seed γ size o L
  | succ k ih =>
    obtain ⟨f⟩ := ih (by omega)
    exact family_step ht (by omega) (spatial k (by omega)).2.2 (fresh k (by omega)) f

end ImbrieModel.Multiscale.FullVolume
