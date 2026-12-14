import imbrie.LogPowerTransport

/-! # The physical data carried between frozen-reference epochs -/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.LogPower
open LogCubedEpochRates

/-- All saved operators are still in the same exact physical normal form.
The input bank includes active and earlier discarded terms, without an
upper support cutoff. Its next epoch will cut it at the new width. -/
structure State (γ t : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) (A ν : ℝ)
    (d r : ℕ) (marks : Region L) (loss : ℝ) where
  D : Interaction L (Region L)
  P : Interaction L (Region L)
  X : Interaction L (Region L)
  U : Frame L
  form : inEigenbasis U (boxHam γ ω o L) = bareDiagonal ω o L+D.total+P.total+X.total
  diag : D.RealDiagonal
  diagIntervals : D.Intervals
  collar : 2 ≤ d
  diagWidth : ∀ j, D.term j ≠ 0 → (D.region j).card ≤ d
  reserveHerm : ∀ j, (P.term j).IsHermitian
  reserveAnchor : ∀ j, P.term j ≠ 0 → ∃ i ∈ marks, P.region j ⊆ ball i r
  sourceHerm : ∀ j, (X.term j).IsHermitian
  sourceIntervals : X.Intervals
  sourceMass : X.Bounded ν (Real.exp (-A))
  transport : TransportBudget loss U

variable {γ t : ℝ} {o : ℤ} {ω : Disorder} {L : ℕ} {A ν loss : ℝ}
  {d r : ℕ} {marks : Region L}

def State.energy (x : State γ t o ω L A ν d r marks loss) (s : Config L) : ℝ :=
  bareEnergy ω o s+x.D.energy s

theorem State.energy_eq (x : State γ t o ω L A ν d r marks loss) :
    diagonal (fun s => (x.energy s:ℂ)) = bareDiagonal ω o L+x.D.total := by
  rw [Interaction.RealDiagonal.total_eq x.diag]
  simp only [State.energy, Complex.ofReal_add, Matrix.diagonal_add, bareDiagonal]

theorem State.installed_form (x : State γ t o ω L A ν d r marks loss) :
    inEigenbasis x.U (boxHam γ ω o L) = diagonal (fun s => (x.energy s:ℂ))+x.P.total+x.X.total := by
  rw [x.energy_eq]
  exact x.form

theorem State.reserve_inside (x : State γ t o ω L A ν d r marks loss) :
    ∀ j, x.P.term j ≠ 0 → x.P.region j ⊆ pad r marks := by
  intro j nz k hk
  obtain ⟨i,hi,fit⟩ := x.reserveAnchor j nz
  exact Finset.mem_biUnion.mpr ⟨i,hi,fit hk⟩

theorem State.reserve_inside_padding (x : State γ t o ω L A ν d r marks loss)
    {radius : ℕ} (grow : r ≤ radius) :
    ∀ j, x.P.term j ≠ 0 → x.P.region j ⊆ pad radius marks := by
  intro j nz k hit
  obtain ⟨i,hi,fit⟩ := x.reserveAnchor j nz
  exact Finset.mem_biUnion.mpr ⟨i,hi,ball_subset_ball (by simpa using grow) (fit hit)⟩

/-- Bare nearest-neighbor terms and all accumulated installed intervals
fit inside the same spin collar around the flipped support. -/
theorem State.local_gaps (x : State γ t o ω L A ν d r marks loss) (F : Region L) :
    LocalEnergyDifferences x.energy F (pad d F) := by
  let H := (QuadraticSettlement.bareBank ω o L).append x.D
  have ints := Interaction.intervals_append (QuadraticSettlement.bareBank_intervals ω o L) x.diagIntervals
  have width (j) (nz : H.term j ≠ 0) : (H.region j).card ≤ d := by
    rcases j with j|j
    · exact (QuadraticSettlement.bareBank_short ω o L j).trans x.collar
    · exact x.diagWidth j nz
  have hd : H.RealDiagonal := by
    rintro (j|j)
    · exact QuadraticSettlement.bareBank_real ω o L j
    · exact x.diag j
  have eq : x.energy = H.energy := by
    have sum : H.total = bareDiagonal ω o L+x.D.total := (Interaction.append_total _ _).trans
      (congrArg (·+x.D.total) (QuadraticSettlement.bareBank_total ω o L))
    have mat := x.energy_eq.trans sum.symm
    rw [hd.total_eq] at mat
    funext s
    simpa only [diagonal_apply_eq, Complex.ofReal_re] using congrArg (fun T : Op L => (T s s).re) mat
  rw [eq]
  let region (j : (Fin L ⊕ Fin (L+1)) ⊕ Region L) : Region L := if H.term j = 0 then ∅ else H.region j
  apply local_differences_of_sum _ (fun j s => (H.term j s s).re) region (fun _ => rfl)
  · intro j s u same
    by_cases z : H.term j = 0
    · simp [z]
    · exact H.diagonal_entry_congr j s u (by simpa only [region, ite_eq_right z] using same)
  · intro j meet
    by_cases z : H.term j = 0
    · simp [region,z]
    simp only [region, ite_eq_right z] at meet ⊢
    obtain ⟨i,hi,hF⟩ := Finset.not_disjoint_iff.mp meet
    intro k hk
    refine Finset.mem_biUnion.mpr ⟨i,hF,?_⟩
    have h₁ : (Finset.Icc i k).card ≤ (H.region j).card :=
      Finset.card_le_card (ints j z i hi k hk)
    have h₂ : (Finset.Icc k i).card ≤ (H.region j).card :=
      Finset.card_le_card (ints j z k hk i hi)
    rw [Fin.card_Icc] at h₁ h₂
    have cap : (H.region j).card ≤ d := width j z
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- The reached original physical bare run gives the initial exact state
for the epoch induction, using the same diagonal and reserve. -/
theorem of_bare {n w : ℕ} (x : FiniteOrder.State γ t o ω L n n w)
    (before : LogSquaredSweep.Transport n n x.U)
    (X : Interaction L (Region L)) (ints : X.Intervals) (herm : ∀ S, (X.term S).IsHermitian)
    (bound : X.Bounded ν (Real.exp (-A))) (eqX : X.total = x.R.total+x.E) :
    ∃ y : State γ t o ω L A ν (max 2 w) w (FiniteOrderHull.marks w t o L ω) (transportLoss 0),
      y.U = x.U ∧ y.D = x.D.bySupport ∧ y.P = x.P.bySupport ∧ y.X = X := by
  refine ⟨{
    D := x.D.bySupport
    P := x.P.bySupport
    X := X
    U := x.U
    form := by rw [x.form, Interaction.bySupport_total, Interaction.bySupport_total, eqX]; abel
    diag := grouped_diag x.diag
    diagIntervals := grouped_intervals x.di
    collar := le_max_left ..
    diagWidth := ?_
    reserveHerm := ?_
    reserveAnchor := ?_
    sourceHerm := herm
    sourceIntervals := ints
    sourceMass := bound
    transport := ?_ },rfl,rfl,rfl,rfl⟩
  · intro S live
    obtain ⟨j,rfl,nz⟩ := x.D.bySupport_witness S live
    exact (x.dw j nz).trans (le_max_right ..)
  · intro S
    change star (x.P.piece S) = x.P.piece S
    simp only [Interaction.piece, star_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : x.P.region j = S <;> simp [h, (x.pHerm j).star_eq]
  · intro S live
    obtain ⟨j,rfl,nz⟩ := x.P.bySupport_witness S live
    exact x.marked j nz
  · rw [transportLoss_zero]
    exact TransportBudget.of_sweep before ((div_le_one (by positivity)).mpr (by linarith))

end ImbrieModel.Multiscale.LogPower
