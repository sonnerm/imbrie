import imbrie.LogSquaredStep

/-! # Physical finite-volume runs with a linear number of rotations -/
noncomputable section
open MBL MBL.Imbrie MBL.LightCone BoundedMBL BoundedMBL.Multiscale Filter
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.LogSquaredSweep
open FiniteOrder

private def widen {γ t : ℝ} {o : ℤ} {ω : Disorder} {L n k d w : ℕ}
    (x : State γ t o ω L n k d) (le : d ≤ w) : State γ t o ω L n k w :=
  { x with
    dw := fun j nz => (x.dw j nz).trans le
    pw := fun j nz => (x.pw j nz).trans le
    rwid := fun j nz => (x.rwid j nz).trans le
    marked := by
      intro j nz
      obtain ⟨i,hit,fit⟩ := x.marked j nz
      exact ⟨i,FiniteOrderHull.marks_mono le t o L ω hit,fit.trans (ball_subset_ball (by simpa using le))⟩ }

theorem start_with_error_bank {γ t : ℝ} (sz : |γ| = Real.exp (-t)) (ht : 0 ≤ t) (o : ℤ)
    (L : ℕ) (ω : Disorder) (amp : ∀ j, |transverse ω j| ≤ 1) (n w : ℕ) (wide : 1 ≤ w) :
    ∃ x : State γ t o ω L n 0 w, Controlled x ∧
      (∀ S, x.D.piece S = 0) ∧ (∀ S, x.P.piece S = 0) ∧
      x.R.bySupport = (bareFlips γ ω o L).bySupport ∧ x.E = 0 := by
  let x := widen (seed γ t sz o ω L n amp) wide
  refine ⟨x,⟨?_,?_,?_,transport_one n,?_,?_⟩, ?_, ?_, rfl,rfl⟩
  · intro i
    change (∑ j : Empty, _) ≤ slack t * reserve 0 t
    simp [reserve]
  · intro i
    change (∑ j : Empty, _) ≤ slack t * reserve 0 t
    simp [reserve]
  · intro i
    apply (bareFlips_bound γ (μ 0 t) ω o L amp i).trans
    simp only [μ,Nat.cast_zero,mul_zero,sub_zero,sz,mass,order,zero_div,add_zero,neg_one_mul,slack]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le

  · let Z : Interaction L (Region L) := ⟨id, fun _ => 0, fun _ _ _ _ => Commute.zero_right _⟩
    refine ⟨Z,?_,fun _ nz => (nz rfl).elim,?_⟩
    · change Z.total = 0
      simp [Z,Interaction.total]
    · intro i
      simp [Z,Interaction.weight,errorPrice]
  · intro i
    change ‖lbit (1 : Frame L) i 2 - siteOp i (pauli 2)‖ ≤ _
    simp [lbit]
  · intro S
    change (∑ j : Empty, _) = 0
    simp
  · intro S
    change (∑ j : Empty, _) = 0
    simp

theorem start_with_banks {γ t : ℝ} (sz : |γ| = Real.exp (-t)) (ht : 0 ≤ t) (o : ℤ)
    (L : ℕ) (ω : Disorder) (amp : ∀ j, |transverse ω j| ≤ 1) (n w : ℕ) (wide : 1 ≤ w) :
    ∃ x : State γ t o ω L n 0 w, Controlled x ∧
      (∀ S, x.D.piece S = 0) ∧ (∀ S, x.P.piece S = 0) ∧
      x.R.bySupport = (bareFlips γ ω o L).bySupport := by
  obtain ⟨x,hx,d,p,r,_⟩ := start_with_error_bank sz ht o L ω amp n w wide
  exact ⟨x,hx,d,p,r⟩

theorem start {γ t : ℝ} (sz : |γ| = Real.exp (-t)) (ht : 0 ≤ t) (o : ℤ)
    (L : ℕ) (ω : Disorder) (amp : ∀ j, |transverse ω j| ≤ 1) (n w : ℕ) (wide : 1 ≤ w) :
    ∃ x : State γ t o ω L n 0 w, Controlled x := by
  obtain ⟨x, hx, _, _, _⟩ := start_with_banks sz ht o L ω amp n w wide
  exact ⟨x, hx⟩

/-- At a linear sweep depth the accumulated change of a longitudinal spin is
bounded by an exponential in the coupling logarithm. -/
theorem perturbative_motion_price {t : ℝ} {n : ℕ} (cap : (n:ℝ) ≤ t/2048) :
    (n:ℝ)*2*Real.exp (-(2/3)*t) ≤ Real.exp (-t/32) := by
  have t0 : 0 ≤ t := by linarith only [cap,Nat.cast_nonneg (α:=ℝ) n]
  have count : (n:ℝ)*2 ≤ Real.exp (t/32) := by
    linarith only [cap,t0,Real.add_one_le_exp (t/32)]
  calc
    _ ≤ Real.exp (t/32)*Real.exp (-(2/3)*t) := mul_le_mul_of_nonneg_right count (Real.exp_pos _).le
    _ = Real.exp (t/32 + -(2/3)*t) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [t0])

theorem reaches_controlled : ∀ᶠ t : ℝ in atTop, ∀ (n w : ℕ), (n:ℝ) ≤ t/2048 → 64*(n+2) ≤ w →
    ∀ γ : ℝ, |γ| = Real.exp (-t) → ∀ (o : ℤ) (L : ℕ) (ω : Disorder),
      (∀ j, |transverse ω j| ≤ 1) → ∃ x : State γ t o ω L n n w, Controlled x := by
  filter_upwards [prices,eventually_ge_atTop (0:ℝ)] with t budgets ht
  intro n w cap wide γ sz o L ω amp
  have run (k : ℕ) (hk : k ≤ n) : ∃ x : State γ t o ω L n k w, Controlled x := by
    induction k with
    | zero => exact start sz ht o L ω amp n w (by omega)
    | succ k ih =>
      obtain ⟨x,hx⟩ := ih (by omega)
      exact step x hx (budgets n k cap hk) wide
  exact run n le_rfl

theorem reaches : ∀ᶠ t : ℝ in atTop, ∀ (n w : ℕ), (n:ℝ) ≤ t/2048 → 64*(n+2) ≤ w →
    ∀ γ : ℝ, |γ| = Real.exp (-t) → ∀ (o : ℤ) (L : ℕ) (ω : Disorder),
      (∀ j, |transverse ω j| ≤ 1) → ∃ x : State γ t o ω L n n w,
        ∀ i s r, tail x.U i s r ≤ (2*Real.exp 2)*Real.exp (-(r:ℝ)) := by
  filter_upwards [reaches_controlled] with t run
  intro n w depth wide γ size o L ω amp
  obtain ⟨x,hx⟩ := run n w depth wide γ size o L ω amp
  exact ⟨x,transport_tail hx.trans⟩

end ImbrieModel.Multiscale.LogSquaredSweep
