import imbrie.FrozenEpochTerminalLaw
import imbrie.LogPowerState

/-! # Terminal settlement at any physical log-power handoff -/

noncomputable section
open MBL Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.LogPower

/-- Uniform in the finished epoch index. The inherited support width and
reserve radius supply the terminal padding for this exact physical state. -/
theorem state_certificate {γ t A ν : ℝ} {o : ℤ} {ω : Disorder} {L k d r : ℕ} {marks : Region L}
    (x : State γ t o ω L A ν d r marks (transportLoss k)) (hν : 0 ≤ ν) :
    ∃ V : Frame L, FrozenEpoch.TerminalCertificate γ (Real.exp (-A)) o ω
      (FiniteOrderSettlement.paid r d marks) x.U V := by
  obtain ⟨V,loc,_,box,comm⟩ := FrozenEpoch.settle_banks γ o ω marks r d x.D x.P x.X x.U
    x.diag x.diagIntervals x.diagWidth x.reserveHerm x.reserveAnchor x.form
    (Real.exp_pos _).le (x.sourceMass.weaken hν)
  exact ⟨V,transport_tail x.transport,loc,box,comm⟩

end ImbrieModel.Multiscale.LogPower
