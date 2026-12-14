import imbrie.FullVolumeFamily

/-! # The weighted diagonal and source at the entrance to the full schedule -/
noncomputable section
open MBL Matrix MeasureTheory Filter BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FullVolume
open LogPower LogPowerHull LogSquaredSweep LogCubedBareResponse FiniteOrder

/-- The seed family, with the displacement of the dressed longitudinal spins
of its physical state from the bare ones. -/
theorem eventually_seed_moved (P : DisorderLaw) : ∀ᶠ t : ℝ in atTop,
    ∀ γ : ℝ, |γ| = Real.exp (-t) → ∀ (o : ℤ) (L : ℕ), ∃ f : Family P γ t o L 0,
      ∀ ω, ∃ z : LogPower.State γ t o (clipTransverse ω) L (fullExponent t 0) (fullWeight t 0)
        (fullInheritedCollar t 0) (fullInheritedReserve t 0) (f.history.certificate.mask ω) (transportLoss 0),
        z.D = f.D ω ∧ z.X = f.X ω ∧ z.P = f.reserve ω ∧
        ∀ i : Fin L, ‖lbit z.U i 2 - siteOp i (pauli 2)‖ ≤ t/1024*Real.exp (-(2/3)*t) := by
  filter_upwards [reaches_errorControl,LogPowerHull.eventually_seed P,lastOrder_linear,
    eventually_ge_atTop (512000000:ℝ)] with t attained seed linear cold
  intro γ size o L
  let n := lastOrder t
  let w := LogSquaredSchedule.width ⌊t/2000000⌋₊
  have t0 : 0 ≤ t := by linarith only [cold]
  have n₁ : (1:ℝ) ≤ n := by linarith only [linear,cold]
  have hn : 1 ≤ n := by exact_mod_cast n₁
  obtain ⟨cap,wide,_⟩ := order_room t0 hn (le_rfl : n ≤ lastOrder t)
  obtain ⟨H,sp,marks⟩ := seed o L
  obtain ⟨B,E,ctrl⟩ := attained n w cap wide γ size o L
  have slope := bare_handoff_response (by linarith only [cold]) n cap
  obtain ⟨f,dr,dm,pr,pm,physical⟩ := seed_family_with_reserve rfl H sp marks (by linarith only [cold]) hn cap linear ctrl slope.1 slope.2
  have wt : fullWeight t 0 = LogCubedEpochRates.initialWeight 0 t := by simp [fullWeight,fullWeight0]
  have aa : allowance t 0 = Real.exp (-t/8) := by simp [allowance]
  have scale : sourceSlope 0 t = allowance t 0 := by rw [aa]; unfold sourceSlope slopeExponent; norm_num; ring
  have n2 : 2*(n:ℝ) ≤ Real.exp (t/4) := by linarith only [cap,t0,Real.add_one_le_exp (t/4)]
  have dresp : (n:ℝ)*sourceRate 0 t ≤ allowance t 0 := by
    rw [aa,bare_source_zero]
    apply (mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ Real.exp (t/4) by linarith only [n2,Nat.cast_nonneg (α:=ℝ) n]) (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]; linarith only [t0]
  have dmass : slack t*reserve n t ≤ allowance t 0 := by
    rw [aa]; unfold slack reserve
    calc
      _ ≤ Real.exp (t/16)*(Real.exp (t/4)*Real.exp (-t)) := by gcongr
      _ ≤ _ := by rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]; linarith only [t0]
  have zeroWeight : 0 ≤ fullWeight t 0 := by simpa [fullWeight,fullWeight0_eq] using (show 0 ≤ t/1000000 by positivity)
  have moved (ω) : ∃ z : LogPower.State γ t o (clipTransverse ω) L (fullExponent t 0) (fullWeight t 0)
      (fullInheritedCollar t 0) (fullInheritedReserve t 0) (f.history.certificate.mask ω) (transportLoss 0),
      z.D = f.D ω ∧ z.X = f.X ω ∧ z.P = B.P (clipTransverse ω) ∧
      ∀ i : Fin L, ‖lbit z.U i 2 - siteOp i (pauli 2)‖ ≤ t/1024*Real.exp (-(2/3)*t) := by
    rw [wt,show fullExponent t 0 = LogCubedEpochRates.exponent 0 t by simp [fullExponent]]
    obtain ⟨z,hd,hx,hp,hm⟩ := physical ω
    exact ⟨z,hd,hx,hp,fun i => (hm i).trans
      (mul_le_mul_of_nonneg_right (by linarith only [cap]) (Real.exp_pos _).le)⟩
  refine ⟨⟨f.history,f.spatial,f.oldPad,f.bankRadius,f.reserveFits,f.padFits,f.readFits,f.D,f.X,
    f.dIndex,f.xIndex,f.dReads,f.xReads,zeroWeight,?_,?_,?_,fun ω => B.P (clipTransverse ω),?_,?_,?_⟩,moved⟩
  · intro ω i
    rw [wt]
    exact (dm ω i).trans dmass
  · rw [wt]
    exact response_weaken_slope dr dresp
  · rw [wt,← scale]
    exact f.xResponse
  · intro ω i
    rw [wt]
    exact (pm ω i).trans (by linarith only [dmass,show 0 ≤ allowance t 0 by rw [aa]; positivity])
  · rw [wt]
    apply response_weaken_slope pr
    linarith only [dresp]
  · intro ω
    obtain ⟨z,hd,hx,hp,_⟩ := moved ω
    exact ⟨z,hd,hx,hp⟩

theorem eventually_seed (P : DisorderLaw) : ∀ᶠ t : ℝ in atTop,
    ∀ γ : ℝ, |γ| = Real.exp (-t) → ∀ (o : ℤ) (L : ℕ), Nonempty (Family P γ t o L 0) := by
  filter_upwards [eventually_seed_moved P] with t build γ size o L
  exact ⟨(build γ size o L).choose⟩

end ImbrieModel.Multiscale.FullVolume
