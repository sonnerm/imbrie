import imbrie.FiniteOrderState
import imbrie.BlockComparison

/-! # Uniform terminal estimates for the bare-reference finite-order induction -/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale MeasureTheory Filter
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FiniteOrder

/-- Settle the retained normal form once and keep the exact conjugated remainder.
A scalar on empty support is absorbed in the terminal diagonal. -/
theorem settle_state_with_remainder {γ t : ℝ} {o : ℤ} {ω : Disorder} {L n w : ℕ}
    (x : State γ t o ω L n n w) :
    ∃ V : Frame L, RepairLocal (FiniteOrderHull.paid w (w+max w 2) t o L ω) V ∧
      RepairFixesExterior (FiniteOrderHull.paid w (w+max w 2) t o L ω) V ∧
      ∃ D : Op L, D.IsDiag ∧
        inEigenbasis (V*x.U) (boxHam γ ω o L) = D + inEigenbasis V (x.R.total+x.E) ∧
        ∃ D' : Op L, D'.IsDiag ∧ ‖inEigenbasis (V*x.U) (boxHam γ ω o L)-D'‖ ≤
          (L:ℝ)*(mass n t+(n:ℝ)*Real.exp (-((n:ℝ)+2)*t)) := by
  have herm : x.R.total.IsHermitian := by
    unfold Interaction.total Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => (x.rHerm j).eq
  obtain ⟨z,hz⟩ := BlockComparison.total_mod_scalar x.R herm (le_refl 0) x.rb
  let Z := (z:ℂ) • (1:Op L)
  obtain ⟨V,loc,fixed,D0,diag,normal,_⟩ := FiniteOrderSettlement.settle_with_exterior ω o (FiniteOrderHull.marks w t o L ω)
    w w x.D x.P x.U (boxHam γ ω o L) (x.R.total+x.E) x.diag x.di x.dw x.pHerm x.marked
    (by rw [x.form]; abel)
  refine ⟨V,loc,fixed,D0,diag,normal,D0+Z,diag.add (Matrix.isDiag_one.smul (z:ℂ)),?_⟩
  have same : inEigenbasis V Z = Z := by simp [Z,inEigenbasis]
  have diff : inEigenbasis V (x.R.total+x.E)-Z = inEigenbasis V ((x.R.total-Z)+x.E) := by
    calc
      _ = inEigenbasis V (x.R.total+x.E)-inEigenbasis V Z := by rw [same]
      _ = _ := by rw [← inEigenbasis_sub]; congr 1; abel
  rw [normal,show D0+inEigenbasis V (x.R.total+x.E)-(D0+Z) = inEigenbasis V (x.R.total+x.E)-Z by abel,
    diff,norm_inEigenbasis]
  exact (norm_add_le ..).trans ((add_le_add hz x.error).trans_eq (by ring))

theorem settle_state {γ t : ℝ} {o : ℤ} {ω : Disorder} {L n w : ℕ}
    (x : State γ t o ω L n n w) :
    ∃ V : Frame L, RepairLocal (FiniteOrderHull.paid w (w+max w 2) t o L ω) V ∧
      ∃ D : Op L, D.IsDiag ∧ ‖inEigenbasis (V*x.U) (boxHam γ ω o L)-D‖ ≤
        (L:ℝ)*(mass n t+(n:ℝ)*Real.exp (-((n:ℝ)+2)*t)) := by
  obtain ⟨V,loc,_,_,_,_,err⟩ := settle_state_with_remainder x
  exact ⟨V,loc,err⟩

theorem eventually_finish (n : ℕ) : ∀ᶠ t : ℝ in atTop,
    mass n t+(n:ℝ)*Real.exp (-((n:ℝ)+2)*t) ≤ Real.exp (-(1/4)*t*n) := by
  have d : (n:ℝ)/4 < order n := by dsimp [order]; linarith
  filter_upwards [eventually_ge_atTop (0:ℝ),QuadraticSweep.absorb (1+(n:ℝ)) d] with t ht cost
  have hi : Real.exp (-((n:ℝ)+2)*t) ≤ mass n t := by
    apply Real.exp_le_exp.mpr
    dsimp [order]
    nlinarith only [ht,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) ht]
  calc
    _ ≤ mass n t+(n:ℝ)*mass n t := add_le_add_right (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)) _
    _ = (1+(n:ℝ))*mass n t := by ring
    _ ≤ _ := cost.trans_eq (by congr 1; ring)

/-- The spatial constants are chosen from a fixed exponential incoming tail
and a fixed law on terminal hulls, before the widths, orders, and couplings. -/
theorem uniform_terminal_constants :
    ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧ ∀ (P : DisorderLaw) (n w : ℕ),
      ∀ᶠ t : ℝ in atTop, ∀ γ : ℝ,
        (∀ (o : ℤ) (L : ℕ) (ω : Disorder), (∀ j, |transverse ω j| ≤ 1) →
          ∃ x : State γ t o ω L n n w, ∀ i s r, tail x.U i s r ≤ Real.exp (-(r:ℝ))) →
        ScaleApproximation P γ t (1/4) κ K n := by
  obtain ⟨κ,K,hκ,hK,tailLaw⟩ := terminal_repair_frame_law_for_frames 1 1 zero_lt_one
    1 (10*Real.exp (9/2)) zero_lt_one
  refine ⟨κ,K,hκ,hK,?_⟩
  intro P n w
  filter_upwards [eventually_finish n,FiniteOrderHull.eventually_law_paid P w (w+max w 2)] with t budget hull
  intro γ have_state o L
  let H := FiniteOrderHull.paid w (w+max w 2) t o L
  have pick (ω : Disorder) : ∃ U V : Frame L, (∀ j, |transverse ω j| ≤ 1) →
      (∀ i s r, tail U i s r ≤ Real.exp (-(r:ℝ))) ∧ RepairLocal (H ω) V ∧
      ∃ D : Op L, D.IsDiag ∧ ‖inEigenbasis (V*U) (boxHam γ ω o L)-D‖ ≤
        (L:ℝ)*Real.exp (-(1/4)*t*n) := by
    by_cases amp : ∀ j, |transverse ω j| ≤ 1
    · obtain ⟨x,incoming⟩ := have_state o L ω amp
      obtain ⟨V,loc,D,diag,err⟩ := settle_state x
      exact ⟨x.U,V,fun _ => ⟨incoming,loc,D,diag,err.trans (mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg _))⟩⟩
    · exact ⟨1,1,fun h => (amp h).elim⟩
  choose U V cert using pick
  refine ⟨fun ω => V ω*U ω,?_,?_⟩
  · filter_upwards [ae_transverse_bound P] with ω amp
    simpa only [MFI.opNorm_eq] using (cert ω amp).2.2
  · apply tailLaw U H V
    · filter_upwards [ae_transverse_bound P] with ω amp i s r _
      simpa only [neg_one_mul,one_mul] using (cert ω amp).1 i s r
    · intro i m
      simpa only [neg_one_mul] using hull o L i m
    · exact (ae_transverse_bound P).mono fun ω amp => (cert ω amp).2.1

end ImbrieModel.Multiscale.FiniteOrder
