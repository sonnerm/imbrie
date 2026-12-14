import imbrie.LogSquaredLocalBounds
import imbrie.LogSquaredErrorTransport
import imbrie.LogSquaredFrame
import imbrie.FiniteOrderStep
import imbrie.ext.bounded_mbl.OrbitalPassingStep

/-! # Sequential physical rotations at a fixed maximal support width -/
noncomputable section
open MBL MBL.Imbrie MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale Filter
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.LogSquaredSweep
open FiniteOrder
private abbrev threshold (t : ℝ) := Real.exp (-t/8)

structure Controlled {γ t : ℝ} {o : ℤ} {ω : Disorder} {L n k w : ℕ}
    (x : State γ t o ω L n k w) : Prop where
  wd : x.D.Bounded (μ k t) (slack t*reserve k t)
  wp : x.P.Bounded (μ k t) (slack t*reserve k t)
  wr : x.R.Bounded (μ k t) (slack t*mass k t)
  trans : Transport n k x.U
  localError : ∃ X : Interaction L (Region L), X.total = x.E ∧ X.Intervals ∧
    X.Bounded (errorWeight k t) (errorPrice n k t)
  motion : ∀ i : Fin L, ‖lbit x.U i 2 - siteOp i (pauli 2)‖ ≤
    (k:ℝ)*2*Real.exp (-(2/3)*t)

/-- Expose the three interaction banks of the actual physical update by
their support, so a family of runs can be compared across samples. -/
theorem step_with_error_bank {γ t : ℝ} {o : ℤ} {ω : Disorder} {L n k w : ℕ}
    (x : State γ t o ω L n k w) (h : Controlled x) (budget : Prices n k t)
    (wide : 64*(n+2) ≤ w) (X : Interaction L (Region L))
    (xsum : X.total = x.E) (xint : X.Intervals) (xb : X.Bounded (errorWeight k t) (errorPrice n k t)) :
    let A := FiniteOrderTrial.generator w (Real.exp (-t/8)) o ω x.R
    let S := FiniteOrderTrial.accepted w (Real.exp (-t/8)) o ω x.R
    let R := (x.D.append x.P).append x.R
    let Q := (SweptPulledLie.correction A R S).hermitianPart.short w
    let Z := ((errorTransport A X).append ((SweptPulledLie.correction A R S).hermitianPart.long w)).bySupport
    ∃ y : State γ t o ω L n (k+1) w, Controlled y ∧
      y.D.bySupport = (x.D.append x.R.diagPart).bySupport ∧
      y.P.bySupport = (x.P.append (FiniteOrderTrial.deferred w (Real.exp (-t/8)) o ω x.R)).bySupport ∧
      y.R.bySupport = Q.bySupport ∧
      Z.total = y.E ∧ Z.Intervals ∧ Z.Bounded (errorWeight (k+1) t) (errorPrice n (k+1) t) := by
  let A := FiniteOrderTrial.generator w (threshold t) o ω x.R
  let S := FiniteOrderTrial.accepted w (threshold t) o ω x.R
  let R := (x.D.append x.P).append x.R
  let T := (SweptPulledLie.correction A R S).hermitianPart
  let Q := T.short w
  let E := T.long w
  have diff : μ k t - μ (k+1) t = 16 := by unfold μ; push_cast; ring
  have next : μ (k+1) t ≤ μ k t := by linarith
  have μ0 : 0 ≤ μ k t := by linarith only [budget.room,next]
  have A_bound : A.Bounded (μ k t) (gen k t) := fun i =>
    ((FiniteOrderTrial.generator_weighted w (threshold t) (Real.exp_pos _) o ω μ0
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) x.ri x.rwid h.wr) i).trans budget.generator
  have splitBounds := FiniteOrderTrial.source_weighted w (threshold t) o ω h.wr
  have S_bound : S.Bounded (μ k t) (bulkMass t) := fun i => (splitBounds.1 i).trans budget.accepted
  have R_bound : R.Bounded (μ k t) (bulkMass t) := fun i =>
    (Interaction.bounded_append (Interaction.bounded_append h.wd h.wp) h.wr i).trans budget.input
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
  have cancel := FiniteOrderTrial.cancel w (threshold t) (Real.exp_pos _) o ω x.ri x.rwid x.rHerm
  let q := 4*Real.exp 1*gen k t/(μ k t-μ (k+1) t)
  have qa : q ≤ gen k t := by
    dsimp only [q]
    rw [diff,div_le_iff₀ (by norm_num : (0:ℝ)<16)]
    have factor : 4*Real.exp 1 ≤ 16 := by linarith only [Real.exp_one_lt_d9]
    exact (mul_le_mul_of_nonneg_right factor (Real.exp_pos _).le).trans_eq (mul_comm ..)
  have half : q ≤ 1/2 := by
    have one : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    linarith only [qa,budget.motion,one]
  have price : (bulkMass t+2*bulkMass t)*q/(1-q) ≤ mass (k+1) t := by
    refine le_trans ?_ budget.correction
    apply (div_le_iff₀ (by linarith only [half])).mpr
    have z : 0 ≤ bulkMass t := (Real.exp_pos _).le
    have a : 0 ≤ gen k t := (Real.exp_pos _).le
    nlinarith only [mul_le_mul_of_nonneg_left qa (show 0 ≤ 3*bulkMass t by positivity),
      mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1-q by linarith) (show 0 ≤ 6*(bulkMass t*gen k t) by positivity)]
  obtain ⟨rotated,Q_herm,Q_int,Q_width,Q_bound,E_bound⟩ :=
    rotate_bounded w (by omega) A R S (bareDiagonal ω o L) A_sk cancel
      (bareDiagonal_isHermitian ω o L) R_herm S_herm A_int R_int S_int
      (by linarith only [budget.room] : 0 ≤ μ (k+1) t) (by linarith : μ (k+1) t < μ k t)
      (Real.exp_pos _).le (Real.exp_pos _).le A_bound R_bound S_bound
      (show q < 1 by linarith only [half]) price
  have decay : Real.exp (-(μ (k+1) t*w))*mass (k+1) t ≤ Real.exp (-(((n:ℝ)+2)*t)) := by
    have wn : 64*((n:ℝ)+2) ≤ w := by exact_mod_cast wide
    have expBound : μ (k+1) t*w ≥ ((n:ℝ)+2)*t := by
      nlinarith only [mul_le_mul_of_nonneg_right budget.lower (Nat.cast_nonneg (α:=ℝ) w),
        mul_le_mul_of_nonneg_left wn budget.pos]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le ((mass_le budget.pos _).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr budget.pos)))).trans (Real.exp_le_exp.mpr (by linarith))
  have discard := E_bound.trans (mul_le_mul_of_nonneg_left decay (Nat.cast_nonneg _))
  have one : 1 ≤ slack t := Real.one_le_exp (by linarith only [budget.pos] : 0 ≤ t/16)
  have cost : errorWeight k t - errorWeight (k+1) t = μ k t - μ (k+1) t := by unfold errorWeight; ring
  have retain (j : ℕ) : errorWeight j t ≤ μ j t := by unfold errorWeight; linarith only [budget.pos]
  obtain ⟨sum,ints,bd⟩ := transport_error A X A_sk A_int xint
    (η' := errorWeight (k+1) t) (by unfold errorWeight; linarith only [budget.lower,budget.pos])
    (by unfold errorWeight; linarith only [diff]) (Real.exp_pos _).le (errorPrice_nonneg ..)
    (A_bound.weaken (retain k)) xb (by rw [cost]; exact half)
  obtain ⟨elong,eb⟩ := long_error w A R S (bareDiagonal ω o L) cancel A_int R_int S_int
    (by linarith only [budget.room] : 0 ≤ μ (k+1) t) (by linarith : μ (k+1) t < μ k t)
    (Real.exp_pos _).le (Real.exp_pos _).le A_bound R_bound S_bound
    (show q < 1 by linarith only [half]) price (retain (k+1))
  have eBound : E.Bounded (errorWeight (k+1) t) (discardPrice n t) := by
    intro i
    apply (eb i).trans
    simpa only [neg_mul] using discard_price (w:=w) (k:=k) (n:=n) budget.pos wide
  let Z := ((errorTransport A X).append E).bySupport
  have zsum : Z.total = inEigenbasis (rotation x) x.E + E.total := by
    rw [Interaction.bySupport_total,Interaction.append_total,sum,xsum]
    rfl
  have zint : Z.Intervals := grouped_intervals (Interaction.intervals_append ints elong)
  have zb : Z.Bounded (errorWeight (k+1) t) (errorPrice n (k+1) t) := by
    rw [errorPrice_succ]
    exact Interaction.bySupport_bounded (Interaction.bounded_append bd eBound)
  refine ⟨install x budget.pos le_rfl Q E.total Q_herm Q_int Q_width
    (Q_bound.weaken (by linarith only [budget.room])) discard rotated, ⟨?_,?_,?_,?_,?_,?_⟩,
    rfl,rfl,rfl,zsum,zint,zb⟩
  · intro i
    apply ((Interaction.bounded_append h.wd splitBounds.2.2).weaken next i).trans
    rw [reserve_succ]
    nlinarith only [mul_le_mul_of_nonneg_left (mass_le budget.pos k) (show 0 ≤ slack t from (Real.exp_pos _).le),
      mul_nonneg (show 0 ≤ slack t from (Real.exp_pos _).le) (Real.exp_pos (-t)).le]
  · intro i
    apply ((Interaction.bounded_append h.wp splitBounds.2.1).weaken next i).trans
    rw [reserve_succ]
    nlinarith only [mul_le_mul_of_nonneg_left (mass_le budget.pos k) (show 0 ≤ slack t from (Real.exp_pos _).le)]
  · exact fun i => (Q_bound i).trans (le_mul_of_one_le_left (Real.exp_pos _).le one)
  · exact transport_step h.trans A A_int rfl A_sk (Real.exp_pos _).le
      (A_bound.weaken (budget.room.trans next)) budget.motion
  · exact ⟨Z,zsum,zint,zb⟩
  · intro i
    let V := rotation x
    let Z := siteOp i (pauli 2)
    change ‖lbit (V*x.U) i 2 - Z‖ ≤ _
    have pull : lbit (V*x.U) i 2 - lbit x.U i 2 =
        inEigenbasis (star x.U) (lbit V i 2 - Z) := by
      simp only [Z,lbit,inEigenbasis,Unitary.coe_star,star_star,Submonoid.coe_mul,star_mul,
        mul_sub,sub_mul,Matrix.mul_assoc]
    have increment := FreeRotation.pauli_motion A V rfl A_sk μ0 (Real.exp_pos _).le A_bound i 2
    have size : gen k t ≤ Real.exp (-(2/3)*t) := by
      apply Real.exp_le_exp.mpr
      unfold order
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) budget.pos]
    refine (norm_sub_le_norm_sub_add_norm_sub (lbit (V*x.U) i 2) (lbit x.U i 2) Z).trans ?_
    rw [pull,norm_inEigenbasis]
    calc
      _ ≤ 2*gen k t + (k:ℝ)*2*Real.exp (-(2/3)*t) := add_le_add increment (h.motion i)
      _ ≤ 2*Real.exp (-(2/3)*t) + (k:ℝ)*2*Real.exp (-(2/3)*t) := by gcongr
      _ = _ := by push_cast; ring

theorem step_with_banks {γ t : ℝ} {o : ℤ} {ω : Disorder} {L n k w : ℕ}
    (x : State γ t o ω L n k w) (h : Controlled x) (budget : Prices n k t)
    (wide : 64*(n+2) ≤ w) :
    let A := FiniteOrderTrial.generator w (Real.exp (-t/8)) o ω x.R
    let S := FiniteOrderTrial.accepted w (Real.exp (-t/8)) o ω x.R
    let R := (x.D.append x.P).append x.R
    let Q := (SweptPulledLie.correction A R S).hermitianPart.short w
    ∃ y : State γ t o ω L n (k+1) w, Controlled y ∧
      y.D.bySupport = (x.D.append x.R.diagPart).bySupport ∧
      y.P.bySupport = (x.P.append (FiniteOrderTrial.deferred w (Real.exp (-t/8)) o ω x.R)).bySupport ∧
      y.R.bySupport = Q.bySupport := by
  obtain ⟨X,hX,hI,hB⟩ := h.localError
  obtain ⟨y,hy,hD,hP,hR,_⟩ := step_with_error_bank x h budget wide X hX hI hB
  exact ⟨y,hy,hD,hP,hR⟩

theorem step {γ t : ℝ} {o : ℤ} {ω : Disorder} {L n k w : ℕ}
    (x : State γ t o ω L n k w) (h : Controlled x) (budget : Prices n k t)
    (wide : 64*(n+2) ≤ w) : ∃ y : State γ t o ω L n (k+1) w, Controlled y := by
  obtain ⟨y, hy, _, _, _⟩ := step_with_banks x h budget wide
  exact ⟨y, hy⟩

end ImbrieModel.Multiscale.LogSquaredSweep
