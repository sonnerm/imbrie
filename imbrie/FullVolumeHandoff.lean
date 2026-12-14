import imbrie.FullVolumeBanks
import imbrie.FullVolumeSourceFees
import imbrie.FullVolumeFieldReads

/-! # Mass, response and coordinate bounds after the exact rotation -/
noncomputable section
open MBL Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FullVolume.Family
open LogPower LogPowerHull FrozenEpoch FiniteOrder Interaction LogCubedBareResponse
variable {L k : ℕ} {P : DisorderLaw} {γ t : ℝ} {o : ℤ}
variable (f : Family P γ t o L k)

theorem outgoing_mass (ht : 10000000 ≤ Real.sqrt t) (hj : k < fullDepth t) (ω) :
    (f.outgoingD ω).Bounded (fullWeight t (k+1)) (allowance t (k+1)) := by
  have rot := full_rotation_room ht hj
  have gain := (FiniteOrderTrial.source_weighted 0 0 o ω
    (H:=(f.X ω).short (fullWindow t k)) (bounded_select _ (f.source_mass ω))).2.2
  have bound := (bySupport_bounded (bounded_append (f.dMass ω) gain)).weaken (rot.loss.le.trans rot.middle)
  intro i
  exact (bound i).trans (by rw [allowance_succ]; linarith only [(allowance_room ht hj.le).1])

/-- The physical reserve collects only deferred source terms at each step. -/
theorem outgoing_reserve_mass (ht : 10000000 ≤ Real.sqrt t) (hj : k < fullDepth t) (ω) :
    (f.outgoingReserve ω).Bounded (fullWeight t (k+1)) (2*allowance t (k+1)) := by
  have rot := full_rotation_room ht hj
  have deferredMass : (f.rejected ω).Bounded (fullWeight t k) (2*Real.exp (-fullExponent t k)) :=
    bounded_select _ (((f.X ω).short (fullWindow t k)).offPart_bound (bounded_select _ (f.source_mass ω)))
  have bd := (bySupport_bounded (bounded_append (f.reserveMass ω) deferredMass)).weaken (rot.loss.le.trans rot.middle)
  intro i
  exact (bd i).trans (by rw [allowance_succ]; linarith only [(allowance_room ht hj.le).1])

theorem outgoing_response {paid : Disorder → Hulls L} {R : ℕ}
    (ht : 10000000 ≤ Real.sqrt t) (hj : k < fullDepth t)
    (fib : TrialFiber f.reference paid f.old.mask (fullGap t k) (fullWindow t k) R)
    (mass : ∀ ω, (f.rotationBank ω).Bounded (fullMiddleWeight t k) (fullGeneratorMass t k))
    (resp : BankResponse o paid f.rotationBank (fullMiddleWeight t k) (Real.exp (fullExponent t k/8))) :
    BankResponse o paid f.outgoingD (fullWeight t (k+1)) (allowance t (k+1)) ∧
    BankResponse o paid f.outgoingX (fullWeight t (k+1)) (allowance t (k+1)) := by
  let G := Real.exp (fullExponent t k/8)
  let p := fullGeneratorMass t k
  have p0 : 0 < p := Real.exp_pos _
  have G0 : 0 ≤ G := (Real.exp_pos _).le
  have rel : BankResponse o paid f.rotationBank (fullMiddleWeight t k) ((G/p)*p) := by
    simpa only [div_mul_cancel₀ _ p0.ne'] using resp
  have rot := full_rotation_room ht hj
  have weak := rot.loss.le.trans rot.middle
  have xresp := f.xResponse.enlarge_paid fib.clear_ref
  have dresp := f.dResponse.enlarge_paid fib.clear_ref
  have ac := f.selected_response fib
  have corr := full_correction_response f.rotationBank f.X f.selected (by linarith only [rot.warm])
    rot.loss p0.le (Real.exp_pos _).le (show 0 ≤ 2*Real.exp (-fullExponent t k) by positivity)
    (div_nonneg G0 p0.le) (fun ω _ _ => mass ω) (fun ω _ _ => (f.source_mass ω).weaken rot.middle)
    (fun ω _ _ => (f.selected_mass ω).weaken rot.middle) rel (xresp.weaken_weight rot.middle)
    (ac.weaken_weight rot.middle) rot.half
  change BankResponse o paid (fun ω => SweptPulledLie.correction (f.rotationBank ω) (f.X ω) (f.selected ω))
    (fullWeight t (k+1)) (correctionSlope (fullLieRatio t k) (Real.exp (-fullExponent t k))
      (2*Real.exp (-fullExponent t k)) (G/fullGeneratorMass t k) (allowance t k) (2*allowance t k)) at corr
  have c : BankResponse o paid (fun ω => SweptPulledLie.correction (f.rotationBank ω) (f.X ω) (f.selected ω))
      (fullWeight t (k+1)) (allowance t k) := ⟨corr.measurable_bank,fun ω i x y hx hy =>
    (corr.secant ω i x y hx hy).trans (mul_le_mul_of_nonneg_right
      (full_correction_slope_price ht hj G0 le_rfl) (abs_nonneg _))⟩
  rw [allowance_succ,two_mul]
  exact ⟨(((dresp.append ((xresp.short _).diagPart)).weaken_weight weak).bySupport),
    (((((xresp.long _).weaken_weight weak).append c).bySupport).hermitianPart)⟩

theorem outgoing_reads (r : ℕ) (bank : f.bankRadius ≤ r) (ref : f.radius ≤ r)
    (mask : f.reference.collar+f.old.radius ≤ r) :
    Reads o r f.outgoingD ∧ Reads o r f.outgoingX := by
  have x := f.xReads.mono bank
  have d := f.dReads.mono bank
  have ac := (trial_reads (g:=fullGap t k) (old:=f.old) (x.short (fullWindow t k)) f.gapReads ref mask).1
  have g := f.generator_reads (fullCutRadius t k) (fullWindow t k) (fullGap t k) f.old ref mask
  exact ⟨(d.append ((x.short _).diagPart)).bySupport,
    (((x.long _).append (g.correction x ac)).bySupport).hermitianPart⟩

end ImbrieModel.Multiscale.FullVolume.Family
