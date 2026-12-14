import imbrie.FiniteOrderState
import imbrie.FiniteOrderTrial
import imbrie.FiniteOrderLie

/-! # One physical step of the finite-order bare-reference construction -/

noncomputable section

open MBL MBL.Imbrie MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale Filter
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FiniteOrder

private abbrev threshold (t : ℝ) : ℝ := Real.exp (-t/8)

/-- The frame is the exponential of the supported homological generator
built from the passing terms of the current source. -/
def rotation {γ t : ℝ} {o : ℤ} {ω : Disorder} {L n k w : ℕ}
    (x : State γ t o ω L n k w) : Frame L :=
  ClearSweep.frame (FiniteOrderTrial.generator w (threshold t) o ω x.R)
    (FiniteOrderTrial.generator_skew w (threshold t) o ω x.rHerm)

theorem total_hermitian {L : ℕ} {ι : Type} [Fintype ι] (A : Interaction L ι)
    (herm : ∀ j, (A.term j).IsHermitian) : A.total.IsHermitian := by
  change star A.total = A.total
  rw [Interaction.total, star_sum]
  exact Finset.sum_congr rfl fun j _ => (herm j).eq

theorem reserve_succ (k : ℕ) (t : ℝ) :
    reserve (k+1) t = reserve k t + 2*Real.exp (-t) := by
  unfold reserve
  push_cast
  ring_nf

/-- Install the diagonal and the rejected terms after an exact rotation.
Both finite-order schedules use the same physical update, with their own
estimates for the retained interaction and the truncation error. -/
def install {γ t : ℝ} {o : ℤ} {ω : Disorder} {L n k w wNext : ℕ}
    (x : State γ t o ω L n k w) (t0 : 0 ≤ t) (wider : w ≤ wNext)
    {ι : Type} [Fintype ι] (Q : Interaction L ι) (E : Op L)
    (Q_herm : ∀ j, (Q.term j).IsHermitian) (Q_int : Q.Intervals)
    (Q_width : ∀ j, Q.term j ≠ 0 → (Q.region j).card ≤ wNext)
    (Q_bound : Q.Bounded 0 (mass (k+1) t))
    (E_bound : ‖E‖ ≤ (L:ℝ)*Real.exp (-(((n:ℝ)+2)*t)))
    (rotated : let R := (x.D.append x.P).append x.R
      let S := FiniteOrderTrial.accepted w (Real.exp (-t/8)) o ω x.R
      inEigenbasis (rotation x) (bareDiagonal ω o L + R.total) =
        bareDiagonal ω o L + (R.total-S.total) + Q.total + E) :
    State γ t o ω L n (k+1) wNext := by
  let S := FiniteOrderTrial.accepted w (threshold t) o ω x.R
  let P := FiniteOrderTrial.deferred w (threshold t) o ω x.R
  let R := (x.D.append x.P).append x.R
  let V := rotation x
  have parts := FiniteOrderTrial.source_bounds w (threshold t) o ω (μ:=0) le_rfl x.rwid x.rb
  simp only [zero_mul, Real.exp_zero, one_mul] at parts
  have D_width (j) (nz : x.R.diagPart.term j ≠ 0) : (x.R.region j).card ≤ w := by
    apply x.rwid j
    intro zero
    exact nz (by simp [Interaction.diagPart, realDiag, zero])
  have P_width (j) (nz : P.term j ≠ 0) : (P.region j).card ≤ w := by
    apply x.rwid j
    intro zero
    exact nz (by simp [P, FiniteOrderTrial.deferred, Interaction.select, Interaction.offPart,
      Interaction.difference, Interaction.diagPart, realDiag, zero])
  refine {
      DI := x.DI ⊕ x.RI
      PI := x.PI ⊕ x.RI
      RI := _
      D := x.D.append x.R.diagPart
      P := x.P.append P
      R := Q
      U := V*x.U
      E := inEigenbasis V x.E + E
      form := ?_
      diag := ?_
      pHerm := ?_
      rHerm := Q_herm
      di := Interaction.intervals_append x.di (x.R.part_intervals x.ri).1
      pi := Interaction.intervals_append x.pi (FiniteOrderTrial.deferred_intervals w (threshold t) o ω x.ri)
      ri := Q_int
      dw := ?_
      pw := ?_
      rwid := Q_width
      marked := ?_
      db := ?_
      pb := ?_
      rb := Q_bound
      error := ?_ }
  · have comp : inEigenbasis (V*x.U) (boxHam γ ω o L) = inEigenbasis V (inEigenbasis x.U (boxHam γ ω o L)) := by
      simp [inEigenbasis, Matrix.mul_assoc]
    have source : bareDiagonal ω o L + x.D.total + x.P.total + x.R.total = bareDiagonal ω o L + R.total := by
      simp only [R, Interaction.append_total]
      abel
    rw [comp,x.form,source]
    have lin (X Y : Op L) : inEigenbasis V (X+Y) = inEigenbasis V X + inEigenbasis V Y := by
      simp [inEigenbasis, Matrix.mul_add, Matrix.add_mul]
    have step : inEigenbasis V (bareDiagonal ω o L + R.total) =
        bareDiagonal ω o L + (R.total-S.total) + Q.total + E := rotated
    have kept : R.total - S.total = x.D.total + x.R.diagPart.total + (x.P.total + P.total) := by
      simp only [R,S,P,Interaction.append_total]
      rw [FiniteOrderTrial.split w (threshold t) o ω x.R]
      abel
    rw [lin,step,kept]
    simp only [Interaction.append_total]
    abel
  · rintro (j|j)
    · exact x.diag j
    · exact x.R.diagPart_real j
  · rintro (j|j)
    · exact x.pHerm j
    · exact FiniteOrderTrial.deferred_hermitian w (threshold t) o ω x.rHerm j
  · rintro (j|j) nz
    · exact (x.dw j nz).trans wider
    · exact (D_width j nz).trans wider
  · rintro (j|j) nz
    · exact (x.pw j nz).trans wider
    · exact (P_width j nz).trans wider
  · have promote (i : Fin L) (hi : i ∈ FiniteOrderHull.marks w t o L ω) :=
      FiniteOrderHull.marks_mono wider t o L ω hi
    rintro (j|j) nz
    · obtain ⟨i,hi,fit⟩ := x.marked j nz
      exact ⟨i,promote i hi,fit.trans (ball_subset_ball (by simpa using wider))⟩
    · obtain ⟨i,_,fit,fail⟩ := FiniteOrderTrial.deferred_mark w (threshold t) o ω x.ri x.rwid j nz
      exact ⟨i,FiniteOrderHull.mem_of_fail wNext t o ω i wider fail,
        fit.trans (ball_subset_ball (by simpa using wider))⟩
  · intro i
    apply (Interaction.bounded_append x.db parts.2.2 i).trans
    rw [reserve_succ]
    linarith only [mass_le t0 k, Real.exp_pos (-t)]
  · intro i
    apply (Interaction.bounded_append x.pb parts.2.1 i).trans
    rw [reserve_succ]
    linarith only [mass_le t0 k]
  · apply (norm_add_le _ _).trans
    rw [norm_inEigenbasis]
    refine (add_le_add x.error E_bound).trans_eq ?_
    push_cast
    ring_nf

/-- The next state installs the diagonal part, reserves the failed windows,
and retains only the finite-range Lie correction as its new source. The
actual rotation obeys the stated global one-Pauli tail bound. -/
theorem advance (b c : ℝ) (hb : 0 < b) (hc : 0 < c) (w k n : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ {γ : ℝ} {o : ℤ} {ω : Disorder} {L : ℕ}
      (x : State γ t o ω L n k w),
      (∀ i s r, tail x.U i s r ≤ c/2 * Real.exp (-(8*b)*r)) →
      ∃ y : State γ t o ω L n (k+1) (cutoff w n), y.U = rotation x * x.U ∧
        ∀ i s r, tail y.U i s r ≤ c * Real.exp (-b*r) := by
  filter_upwards [eventually_budget w k 12, tail_increment b c hb hc w k] with t budget tail_step
  intro γ o ω L x old_tail
  let A := FiniteOrderTrial.generator w (threshold t) o ω x.R
  let S := FiniteOrderTrial.accepted w (threshold t) o ω x.R
  let R := (x.D.append x.P).append x.R
  let V := rotation x
  let Q := shortCorrection w n A R S
  let E := longCorrection w n A R S
  have μ0 : 0 ≤ weight w t := by unfold weight; positivity [budget.positive]
  have gpos : 0 < threshold t := Real.exp_pos _
  have wider : w ≤ cutoff w n := by
    unfold cutoff
    exact (show w ≤ 32*(w+2) by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have A_bound : A.Bounded (weight w t) (genMass k t) := by
    have h := FiniteOrderTrial.generator_bound w (threshold t) gpos o ω μ0 (Real.exp_pos _).le
      x.ri x.rwid x.rb
    exact fun i => (h i).trans budget.generator
  have S_bound : S.Bounded (weight w t) (bulkMass t) :=
    fun i => ((FiniteOrderTrial.source_bounds w (threshold t) o ω μ0 x.rwid x.rb).1 i).trans budget.accepted
  have R_width (j) (nz : R.term j ≠ 0) : (R.region j).card ≤ w := by
    rcases j with (j|j) | j
    · exact x.dw j nz
    · exact x.pw j nz
    · exact x.rwid j nz
  have R_bound : R.Bounded (weight w t) (bulkMass t) := by
    have h := FiniteSweepTail.raise_weight_at_finite_range R w μ0
      (Interaction.bounded_append (Interaction.bounded_append x.db x.pb) x.rb) R_width
    exact fun i => (h i).trans (by simpa only [sub_zero] using budget.input)
  have A_int : A.Intervals := FiniteOrderTrial.generator_intervals w (threshold t) o ω x.ri
  have S_int : S.Intervals := FiniteOrderTrial.accepted_intervals w (threshold t) o ω x.ri
  have R_int : R.Intervals := Interaction.intervals_append (Interaction.intervals_append x.di x.pi) x.ri
  have A_sk : star A.total = -A.total := FiniteOrderTrial.generator_skew w (threshold t) o ω x.rHerm
  have S_herm : S.total.IsHermitian :=
    total_hermitian S (FiniteOrderTrial.accepted_hermitian w (threshold t) o ω x.rHerm)
  have R_herm : R.total.IsHermitian := by
    apply total_hermitian
    rintro ((j|j)|j)
    · change (x.D.term j).IsHermitian
      rw [x.diag j]
      exact Matrix.isHermitian_diagonal_of_self_adjoint _ (by funext s; simp)
    · exact x.pHerm j
    · exact x.rHerm j
  have cancel := FiniteOrderTrial.cancel w (threshold t) gpos o ω x.ri x.rwid x.rHerm
  obtain ⟨rotated, Q_herm, Q_int, Q_width, Q_bound, E_bound⟩ :=
    rotate_cutoff w k n t 12 budget A R S (bareDiagonal ω o L) A_sk cancel
      (bareDiagonal_isHermitian ω o L) R_herm S_herm A_int R_int S_int A_bound R_bound S_bound
  refine ⟨install x budget.positive.le wider Q E.total Q_herm Q_int Q_width Q_bound E_bound rotated,
    rfl,?_⟩
  exact tail_step A x.U V rfl A_sk A_int A_bound old_tail

end ImbrieModel.Multiscale.FiniteOrder
