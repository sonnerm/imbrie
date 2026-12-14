import imbrie.LogPowerBareError

/-! # Joint physical, field-response and disorder-read induction for the full bare error -/
noncomputable section
open MBL Matrix BoundedMBL BoundedMBL.Multiscale MeasureTheory Filter
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.LogCubedBareResponse
open FiniteOrder LogSquaredSweep Interaction LogCubedEpochFootprint
variable {L : ℕ} {γ t : ℝ} {o : ℤ} {n k w : ℕ} {B : Banks L} {E : Disorder → Interaction L (Region L)}

theorem error_physical_next
    (h : ErrorControl (γ:=γ) (t:=t) (o:=o) (n:=n) (k:=k) (w:=w) B E)
    (budget : LogSquaredSweep.Prices n k t) (wide : 64*(n+2) ≤ w) (ω : Disorder) (amp : ∀ j, |transverse ω j| ≤ 1) :
    let C := nextBanks w t o B
    let Z := nextError w t o B E ω
    ∃ y : State γ t o ω L n (k+1) w, Controlled y ∧
      y.D.bySupport = C.D ω ∧ y.P.bySupport = C.P ω ∧ y.R.bySupport = C.R ω ∧
      Z.total = y.E ∧ Z.Intervals ∧ Z.Bounded (errorWeight (k+1) t) (errorPrice n (k+1) t) := by
  intro C Z
  obtain ⟨x,hx,hd,hp,hr,ee,ei,eb⟩ := h.same_state ω amp
  obtain ⟨y,hy,yd,yp,yr,ze,zi,zb⟩ := step_with_error_bank x hx budget wide (E ω) ee ei eb
  let g := Real.exp (-t/8)
  have D (S : Region L) : x.D.piece S = (B.D ω).piece S := by rw [← hd,piece_grouped]
  have P (S : Region L) : x.P.piece S = (B.P ω).piece S := by rw [← hp,piece_grouped]
  have R (S : Region L) : x.R.piece S = (B.R ω).piece S := by rw [← hr,piece_grouped]
  have gen (T : Region L) : (FiniteOrderTrial.generator w g o ω x.R).piece T =
      (FiniteOrderTrial.generator w g o ω (B.R ω)).piece T := by simp only [generator_piece,accepted_piece,R]
  have raw (T : Region L) : ((x.D.append x.P).append x.R).piece T =
      (((B.D ω).append (B.P ω)).append (B.R ω)).piece T := by simp only [piece_append,D,P,R]
  have acc (T : Region L) : (FiniteOrderTrial.accepted w g o ω x.R).piece T =
      (FiniteOrderTrial.accepted w g o ω (B.R ω)).piece T := by simp only [accepted_piece,R]
  have zEq : errorUpdate w (FiniteOrderTrial.generator w g o ω x.R) ((x.D.append x.P).append x.R)
      (FiniteOrderTrial.accepted w g o ω x.R) (E ω) = Z := by
    apply grouped_ext
    intro S
    exact errorUpdate_congr w S (fun T _ => gen T) (fun T _ => raw T) (fun T _ => acc T) (fun _ _ => rfl)
  refine ⟨y,hy,yd.trans (grouped_ext _ _ ?_),yp.trans (grouped_ext _ _ ?_),
    yr.trans (grouped_ext _ _ ?_),zEq ▸ ze,zEq ▸ zi,zEq ▸ zb⟩
  · intro S
    simp only [piece_append,diag_piece,D,R]
  · intro S
    simp only [piece_append,deferred_piece,P,R]
  · intro S
    rw [piece_short,piece_short]
    split_ifs
    · rw [hermitianPart_piece,hermitianPart_piece]
      exact congrArg (fun X : Op L => (selfAdjointPart ℝ X : Op L))
        (correction_piece_eq_on S (fun T _ => gen T) (fun T _ => raw T) (fun T _ => acc T))
    · rfl

theorem errorControl_step
    (h : ErrorControl (γ:=γ) (t:=t) (o:=o) (n:=n) (k:=k) (w:=w) B E)
    (budget : LogSquaredSweep.Prices n k t) (wide : 64*(n+2) ≤ w) (step : k < n) (ht : 4 ≤ t)
    (price : correctionSlope (4*Real.exp 1*gen k t/(μ k t-μ (k+1) t))
      (bulkMass t) (bulkMass t) (generatorRate k t/gen k t)
      ((k:ℝ)*sourceRate 0 t+2*k*sourceRate 0 t+sourceRate k t) (2*sourceRate k t) ≤ sourceRate (k+1) t) :
    ErrorControl (γ:=γ) (t:=t) (o:=o) (n:=n) (k:=k+1) (w:=w) (nextBanks w t o B) (nextError w t o B E) := by
  obtain ⟨ga,ab,full,regular⟩ := step_response_data h.regular budget wide price
  refine ⟨regular,?_,nextError_reads h,error_physical_next h budget wide⟩
  let a := gen k t
  let q := 4*Real.exp 1*a/(μ k t-μ (k+1) t)
  have a0 : 0 < a := Real.exp_pos _
  have μdiff : μ k t-μ (k+1) t = 16 := by unfold μ; push_cast; ring
  have diff : errorWeight k t-errorWeight (k+1) t = μ k t-μ (k+1) t := by unfold errorWeight; ring
  have same (j : ℕ) : errorWeight j t ≤ μ j t := by unfold errorWeight; linarith only [ht]
  have end0 : 0 ≤ errorWeight (k+1) t := by unfold errorWeight; linarith only [budget.lower,ht]
  have q0 : 0 ≤ q := by dsimp only [q]; rw [μdiff]; positivity
  have qa : q ≤ a := by
    dsimp only [q]
    rw [μdiff,div_le_iff₀ (by norm_num : (0:ℝ)<16)]
    nlinarith only [mul_le_mul_of_nonneg_right (show 4*Real.exp 1 ≤ 16 by linarith only [Real.exp_one_lt_d9]) a0.le]
  have half : q ≤ 1/2 := by
    have one : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
    change 4*Real.exp 1*a/(μ k t-μ (k+1) t) ≤ 1/2
    linarith only [qa,budget.motion,one]
  have d0 : 0 ≤ generatorRate k t/gen k t := by unfold generatorRate slack mass sourceRate gen; positivity
  have out := (ga.weaken_weight (same k)).errorTransport h.error_response end0
    (by linarith only [diff,μdiff]) a0.le (errorPrice_nonneg ..) d0
    (fun ω i c => (ab ω i c).weaken (same k))
    (fun ω i c => by obtain ⟨_,_,_,_,_,_,_,bound⟩ := h.same_state ω (clear_paidOn.mp c).1; exact bound)
    (by rw [diff]; exact half.trans_lt (by norm_num))
  have updated := (out.append ((full.long w).weaken_weight (same (k+1)))).bySupport
  apply response_weaken_slope updated
  rw [diff,errorSlope_succ]
  refine (transport_slope_budget q0 half d0 (Real.exp_pos _).le
    (errorPrice_le_bulk step.le ht) ?_ ?_ (errorSlope_nonneg ..) price).trans ?_
  · unfold sourceRate
    positivity
  · unfold sourceRate
    positivity
  · linarith only [sourceRate_le budget.pos (k+1)]

/-- A single canonical represented error carries its physical mass,
clear-field response, and disorder-coordinate dependence through every bare rotation. -/
theorem reaches_errorControl : ∀ᶠ t : ℝ in atTop, ∀ n w : ℕ, (n:ℝ) ≤ t/2048 →
    64*(n+2) ≤ w → ∀ γ : ℝ, |γ| = Real.exp (-t) → ∀ (o : ℤ) (L : ℕ),
    ∃ B E, ErrorControl (L:=L) (γ:=γ) (t:=t) (o:=o) (n:=n) (k:=n) (w:=w) B E := by
  filter_upwards [LogSquaredSweep.prices,response_price,eventually_ge_atTop (4:ℝ)] with t fees costs ht
  intro n w cap wide γ size o L
  have run (k : ℕ) (step : k ≤ n) :
      ∃ B E, ErrorControl (L:=L) (γ:=γ) (t:=t) (o:=o) (n:=n) (k:=k) (w:=w) B E := by
    induction k with
    | zero => exact ⟨_,_,errorControl_start size (by linarith only [ht]) o n w (by omega)⟩
    | succ j ih =>
      obtain ⟨B,E,h⟩ := ih (by omega)
      exact ⟨_,_,errorControl_step h (fees n j cap (by omega)) wide (by omega) ht (costs n j cap (by omega))⟩
  exact run n le_rfl

end ImbrieModel.Multiscale.LogCubedBareResponse
