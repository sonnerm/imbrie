import imbrie.LogPowerHullSchedule
import imbrie.FrozenEpochTrialResponse
import imbrie.LogPowerHullStability

/-! # Assembling the frozen epoch's clear-field comparison from its hull history -/

noncomputable section
open MBL MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical

namespace ImbrieModel.Multiscale.LogPowerHull
open FiniteOrder FrozenEpoch
variable {P : DisorderLaw} {o : ℤ} {L : ℕ}

/-- The reserve and response halo agree pointwise at the epoch entrance.
The outgoing mask now supplies every hypothesis of the generic field
response theorem for the actual frozen trial. -/
theorem nextHistory_trialFiber (H : History P o L) (oldPad : ℕ) (ref : InstalledReference o L)
    (W R D : ℕ) (g : ℝ) (payGap : W+R ≤ D) (payOld : H.certificate.radius ≤ D)
    (reads : GapReads ref R) (slope0 : 0 ≤ ref.slope) (slope : ref.slope ≤ 1)
    (meas : ∀ i, MeasurableSet {ω | Clear (ref.paid ω) i})
    (old_exact : ref.paid = (H.certificate.pad oldPad).paid) :
    let old := H.certificate.pad oldPad
    let off := off_old_of_paid_ae ref old (Filter.Eventually.of_forall (congrFun old_exact))
    let next := nextHistory H oldPad ref W R g reads slope meas off
    TrialFiber ref (next.certificate.pad D).paid old.mask g W R := by
  intro old off next
  let fresh := freshMarks ref old W R g reads slope meas off
  let added := oldPad+ref.collar+W
  have done : next = H.next added fresh := rfl
  have due : (next.certificate.pad D).paid = (next.grow D).certificate.paid := by
    funext ω
    rw [LocalMarks.paid,LocalMarks.paid,History.mask_grow]
    rfl
  refine ⟨slope0,by linarith only [slope],?_,old.measurable_mem,?_,?_,?_⟩
  · intro ω i clear
    rw [old_exact]
    exact H.clear_old_of_new oldPad added D fresh (by dsimp [added]; omega) ω i
      (by rw [← done,← due]; exact clear)
  · intro ω i x y f hx hy
    exact H.old_mask_eq_of_clear oldPad added D fresh payOld ω i x y
      (by rw [← done,← due]; exact hx) (by rw [← done,← due]; exact hy)
  · intro ω ω' F h s u agree
    exact reads h s u agree
  · intro ω F short interval _ failed i hit
    rw [due]
    exact nextHistory_failed_paid_reads H oldPad ref W R D g payGap reads slope meas off ω F short interval failed i hit

end ImbrieModel.Multiscale.LogPowerHull
