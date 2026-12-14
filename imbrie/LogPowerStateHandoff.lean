import imbrie.LogPowerState
import imbrie.FrozenEpochBanks
import imbrie.FrozenEpochTerminal

/-! # Exact handoff of the active and discarded interactions -/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.LogPower
open LogCubedEpochRates FrozenEpoch LogCubedEpochFootprint Interaction

variable {γ t A ν loss extra : ℝ} {o : ℤ} {ω : Disorder} {L d r slots : ℕ}
  {marks marks' : Region L}

/-- The exact next input. Keep the old and new diagonal and reserve banks,
and repack the entire transported error with the final active terms. -/
theorem handoff (old : State γ t o ω L A ν d r marks loss)
    (x : Stage γ t o ω L A ν (rotations ν) marks' (diagonal (fun s => (old.energy s:ℂ))+old.P.total))
    (h : Control old.U x slots) (E : Interaction L (Region L)) (discarded : Discarded x E)
    (warm : 16 ≤ ν) (cold : 64 ≤ A) (marksGrow : marks ⊆ marks')
    (transportPrice : (rotations ν:ℝ)/((slots:ℝ)+1) ≤ extra) :
    ∃ y : State γ t o ω L (ν*A/1024) (ν/1024) (max d (width A)) (max r (width A)) marks' (loss+extra),
      y.U = x.U ∧ y.D = (old.D.append x.D).bySupport ∧ y.P = (old.P.append x.P).bySupport ∧
      y.X = (x.R.append E).bySupport.hermitianPart := by
  let D := old.D.append x.D
  let P := old.P.append x.P
  let X := (x.R.append E).bySupport
  have diag : D.RealDiagonal := by
    rintro (j|j)
    · exact old.diag j
    · exact x.diag j
  have reserveHerm : ∀ j, (P.term j).IsHermitian := by
    rintro (j|j)
    · exact old.reserveHerm j
    · exact x.pHerm j
  have form : inEigenbasis x.U (boxHam γ ω o L) = bareDiagonal ω o L+D.total+P.total+X.total := by
    refine x.form.trans ((congrArg (fun C : Op L => C+old.P.total+x.D.total+x.P.total+x.R.total+x.E)
      old.energy_eq).trans ?_)
    simp only [D, P, X, Interaction.bySupport_total, Interaction.append_total, discarded.total]
    abel
  have Xherm : X.total.IsHermitian := by
    have realD : D.total.IsHermitian := by
      rw [Interaction.RealDiagonal.total_eq diag]
      exact isHermitian_diagonal_of_self_adjoint _ (by funext s; simp)
    have eq : X.total = inEigenbasis x.U (boxHam γ ω o L)-(bareDiagonal ω o L+D.total+P.total) := by
      rw [form]
      abel
    rw [eq]
    exact (isHermitian_inEigenbasis (boxHam_isHermitian γ ω o L)).sub
      (((bareDiagonal_isHermitian ω o L).add realD).add (FiniteOrder.total_hermitian P reserveHerm))
  have eqX : X.hermitianPart.total = X.total := by
    have adj : IsSelfAdjoint X.total := Xherm.star_eq
    rw [Interaction.hermitianPart_total, adj.coe_selfAdjointPart_apply ℝ]
  have ν₀ : 0 ≤ ν := by linarith only [warm]
  have weightsNow := weights ν₀ (le_rfl : rotations ν ≤ rotations ν)
  have bound := Interaction.bySupport_bounded (Interaction.bounded_append
    (h.wr.weaken (show ν/1024 ≤ weight ν (rotations ν) by linarith only [weightsNow.1,ν₀]))
    (discarded.bounded.weaken (show ν/1024 ≤ errorWeight ν (rotations ν) by linarith only [weightsNow.2.1,ν₀])))
  have final : X.hermitianPart.Bounded (ν/1024) (Real.exp (-(ν*A/1024))) := by
    rw [show -(ν*A/1024) = -ν*A/1024 by ring]
    exact fun i => (bound.hermitianPart i).trans (terminal_mass warm cold)
  obtain ⟨V, factor, pulled⟩ := h.product
  refine ⟨{
    D := D.bySupport
    P := P.bySupport
    X := X.hermitianPart
    U := x.U
    form := by simpa only [Interaction.bySupport_total, eqX] using form
    diag := grouped_diag diag
    diagIntervals := grouped_intervals (Interaction.intervals_append old.diagIntervals x.di)
    collar := old.collar.trans (le_max_left ..)
    diagWidth := ?_
    reserveHerm := ?_
    reserveAnchor := ?_
    sourceHerm := X.hermitianPart_term
    sourceIntervals := (grouped_intervals (Interaction.intervals_append x.ri discarded.intervals)).hermitianPart
    sourceMass := final
    transport := ?_ },rfl,rfl,rfl,rfl⟩
  · intro S live
    obtain ⟨j,rfl,nz⟩ := D.bySupport_witness S live
    rcases j with j|j
    · exact (old.diagWidth j nz).trans (le_max_left ..)
    · exact (x.dw j nz).trans (le_max_right ..)
  · intro S
    change star (P.piece S) = P.piece S
    simp only [Interaction.piece, star_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hit : P.region j = S <;> simp [hit,(reserveHerm j).star_eq]
  · intro S live
    obtain ⟨j,rfl,nz⟩ := P.bySupport_witness S live
    rcases j with j|j
    · obtain ⟨i,hi,fit⟩ := old.reserveAnchor j nz
      exact ⟨i,marksGrow hi,fit.trans (ball_subset_ball (by simp))⟩
    · obtain ⟨i,hi,fit⟩ := x.marked j nz
      exact ⟨i,hi,fit.trans (ball_subset_ball (by simp))⟩
  · rw [factor]
    exact old.transport.product (TransportBudget.of_sweep pulled transportPrice)

/-- The physical epoch can be run and handed off with a specified budget
for observable transport and the same fixed acceptance mask. -/
theorem advance_state (old : State γ t o ω L A ν d r marks loss) (room : Room A ν d)
    (marksGrow : marks ⊆ marks')
    (cover : Covers old.energy (gapFloor A) d (width A) (pad r marks) marks')
    (small : ∀ j < rotations ν, 2*generatorMass A j ≤ 1/((slots:ℝ)+1))
    (transportPrice : (rotations ν:ℝ)/((slots:ℝ)+1) ≤ extra) :
    Nonempty (State γ t o ω L (ν*A/1024) (ν/1024) (max d (width A)) (max r (width A)) marks' (loss+extra)) := by
  obtain ⟨x,h⟩ := run_with_transport room small old.energy old.P old.reserve_inside old.local_gaps
    cover old.U old.X old.sourceIntervals old.sourceHerm old.sourceMass old.installed_form
  obtain ⟨E,eq,ints,bound⟩ := h.localError
  obtain ⟨y,_,_,_,_⟩ := handoff old x h E ⟨eq,ints,bound⟩ room.warm
    (by linarith only [room.cold]) marksGrow transportPrice
  exact ⟨y⟩

/-- The reached state agrees with the same bank recurrence on every
sample, using a forbidden mask that contains the inherited reserve. -/
theorem advance_state_canonical (old : State γ t o ω L A ν d r marks loss) (room : Room A ν d)
    (marksGrow : marks ⊆ marks') (M : Region L) (includes : pad r marks ⊆ M)
    (cover : Covers old.energy (gapFloor A) d (width A) M marks')
    (small : ∀ j < rotations ν, 2*generatorMass A j ≤ 1/((slots:ℝ)+1))
    (transportPrice : (rotations ν:ℝ)/((slots:ℝ)+1) ≤ extra) :
    let b := Banks.run old.energy (gapFloor A) d (width A) M old.local_gaps old.X (rotations ν)
    ∃ y : State γ t o ω L (ν*A/1024) (ν/1024) (max d (width A)) (max r (width A)) marks' (loss+extra),
      y.D = (old.D.append b.D).bySupport ∧ y.P = (old.P.append b.P).bySupport ∧
      y.X = (b.R.append b.E).bySupport.hermitianPart := by
  intro b
  obtain ⟨x,h,rep⟩ := Banks.run_reached room small old.energy old.P
    (fun j nz => (old.reserve_inside j nz).trans includes) old.local_gaps cover
    old.U old.X old.sourceIntervals old.sourceHerm old.sourceMass old.installed_form (rotations ν) le_rfl
  obtain ⟨y,_,dEq,pEq,xEq⟩ := handoff old x h b.E rep.error room.warm
    (by linarith only [room.cold]) marksGrow transportPrice
  have D (S : Region L) : x.D.piece S = b.D.piece S := by rw [← rep.diag,piece_grouped]
  have P (S : Region L) : x.P.piece S = b.P.piece S := by rw [← rep.reserve,piece_grouped]
  have R (S : Region L) : x.R.piece S = b.R.piece S := by rw [← rep.active,piece_grouped]
  exact ⟨y,dEq.trans (grouped_ext (fun S => by simp only [piece_append,D])),
    pEq.trans (grouped_ext (fun S => by simp only [piece_append,P])),
    xEq.trans (congrArg Interaction.hermitianPart (grouped_ext (fun S => by simp only [piece_append,R])))⟩

end ImbrieModel.Multiscale.LogPower
