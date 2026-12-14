import imbrie.LogSquaredLocal

/-! # Weighted input from the attained bare-reference sweep -/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale Filter
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.LogCubedEpochInput
open FiniteOrder LogSquaredSweep

private theorem handoff_budget {t : ℝ} (ht : 4 ≤ t) {n : ℕ} (hn : 1 ≤ n) :
    slack t*mass n t+errorPrice n n t ≤ Real.exp (-(1/8)*t*n) := by
  have t₀ : 0 ≤ t := by linarith
  have n₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have slack₁ : 1 ≤ slack t := Real.one_le_exp (by linarith)
  calc
    _ ≤ slack t*(mass n t+errorPrice n n t) := by
      rw [mul_add]
      exact add_le_add le_rfl (le_mul_of_one_le_left (errorPrice_nonneg ..) slack₁)
    _ ≤ slack t*Real.exp (-(1/4)*t*n) :=
      mul_le_mul_of_nonneg_left (finish_local_budget n ht) (Real.exp_pos _).le
    _ ≤ _ := by
      unfold slack
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_right n₁ t₀, t₀]

/-- Repack the ordinary remainder and the transported discarded terms into
one Hermitian interval bank, retaining the original frame and installed diagonal. -/
theorem handoff_with_bank {γ t : ℝ} {o : ℤ} {ω : Disorder} {L n w : ℕ}
    (x : State γ t o ω L n n w) (h : Controlled x) (ht : 4 ≤ t) (hn : 1 ≤ n)
    {ν : ℝ} (weight : ν ≤ errorWeight n t) (E : Interaction L (Region L))
    (eqE : E.total = x.E) (intervalsE : E.Intervals) (boundE : E.Bounded (errorWeight n t) (errorPrice n n t)) :
    let X := (x.R.bySupport.append E).bySupport.hermitianPart
    X.Intervals ∧ (∀ S, (X.term S).IsHermitian) ∧
      X.Bounded ν (Real.exp (-(1/8)*t*n)) ∧ X.total = x.R.total+x.E ∧
      inEigenbasis x.U (boxHam γ ω o L) =
        diagonal (fun s => (x.referenceEnergy s : ℂ)) + x.P.total + X.total := by
  let Y := (x.R.bySupport.append E).bySupport
  let DD := diagonal (fun s => (x.referenceEnergy s : ℂ))
  have eqY : Y.total = x.R.total+x.E := by
    rw [Interaction.bySupport_total, Interaction.append_total, Interaction.bySupport_total, eqE]
  have DDherm : DD.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (by funext s; simp)
  have herm : Y.total.IsHermitian := by
    have equiv : Y.total = inEigenbasis x.U (boxHam γ ω o L)-(DD+x.P.total) := by
      rw [eqY, x.installed_form]
      dsimp only [DD]
      abel
    rw [equiv]
    exact (isHermitian_inEigenbasis (boxHam_isHermitian γ ω o L)).sub
      (DDherm.add (total_hermitian x.P x.pHerm))
  have sum : Y.hermitianPart.total = x.R.total+x.E := by
    have adj : IsSelfAdjoint Y.total := herm.star_eq
    rw [Interaction.hermitianPart_total, adj.coe_selfAdjointPart_apply ℝ, eqY]
  have lower : errorWeight n t ≤ μ n t := by
    unfold errorWeight
    linarith
  have bound := Interaction.bySupport_bounded (Interaction.bounded_append
    ((Interaction.bySupport_bounded h.wr).weaken (weight.trans lower)) (boundE.weaken weight))
  refine ⟨(grouped_intervals (Interaction.intervals_append (grouped_intervals x.ri) intervalsE)).hermitianPart,
    Y.hermitianPart_term, fun i => (bound.hermitianPart i).trans (handoff_budget ht hn), sum, ?_⟩
  rw [x.installed_form, sum]
  abel

theorem controlled_handoff {γ t : ℝ} {o : ℤ} {ω : Disorder} {L n w : ℕ}
    (x : State γ t o ω L n n w) (h : Controlled x) (ht : 4 ≤ t) (hn : 1 ≤ n)
    {ν : ℝ} (weight : ν ≤ errorWeight n t) :
    ∃ X : Interaction L (Region L), X.Intervals ∧ (∀ S, (X.term S).IsHermitian) ∧
      X.Bounded ν (Real.exp (-(1/8)*t*n)) ∧ X.total = x.R.total+x.E ∧
      inEigenbasis x.U (boxHam γ ω o L) =
        diagonal (fun s => (x.referenceEnergy s : ℂ)) + x.P.total + X.total := by
  obtain ⟨E,eqE,ints,bound⟩ := h.localError
  exact ⟨_,handoff_with_bank x h ht hn weight E eqE ints bound⟩

/-- Before terminal settlement, the linear bare-reference run supplies its
exact absorbed remainder with spatial weight `t/64` and log-squared mass. -/
theorem eventually_input : ∀ᶠ t : ℝ in atTop, ∀ γ : ℝ, |γ| = Real.exp (-t) →
    ∀ (o : ℤ) (L : ℕ) (ω : Disorder), (∀ j, |transverse ω j| ≤ 1) →
    let n := lastOrder t
    let w := LogSquaredSchedule.width ⌊t/2000000⌋₊
    ∃ x : State γ t o ω L n n w, Controlled x ∧
      ∃ X : Interaction L (Region L), X.Intervals ∧ (∀ S, (X.term S).IsHermitian) ∧
        X.Bounded (t/64) (Real.exp (-t^2/4096000000)) ∧ X.total = x.R.total+x.E ∧
        inEigenbasis x.U (boxHam γ ω o L) =
          diagonal (fun s => (x.referenceEnergy s : ℂ)) + x.P.total + X.total := by
  filter_upwards [reaches_controlled, lastOrder_linear, eventually_ge_atTop (512000000:ℝ)] with
    t run linear ht
  intro γ size o L ω amp n w
  have t₀ : 0 ≤ t := by linarith only [ht]
  have n₁ : (1:ℝ) ≤ n := by linarith only [linear, ht]
  have hn : 1 ≤ n := by exact_mod_cast n₁
  obtain ⟨depth, width, _⟩ := order_room t₀ hn (le_rfl : n ≤ lastOrder t)
  obtain ⟨x, hx⟩ := run n w depth width γ size o L ω amp
  have weight : t/64 ≤ errorWeight n t := by
    unfold errorWeight μ
    linarith only [depth]
  obtain ⟨X, ints, herm, bd, sum, form⟩ := controlled_handoff x hx (by linarith only [ht]) hn weight
  refine ⟨x, hx, X, ints, herm, fun i => (bd i).trans (Real.exp_le_exp.mpr ?_), sum, form⟩
  nlinarith only [mul_le_mul_of_nonneg_left linear t₀]

end ImbrieModel.Multiscale.LogCubedEpochInput
