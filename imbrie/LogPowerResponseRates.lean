import imbrie.LogPowerHullSchedule
import imbrie.LogPowerBareErrorBounds

/-! # Scalar field-response budgets across fixed log-power epochs -/

noncomputable section
open Filter

namespace ImbrieModel.Multiscale.LogPower
open LogCubedEpochRates (coefficients coefficients_pos exponent initialWeight rotations)
open LogCubedBareResponse (sourceRate sourceRate_le errorSlope)
open LogPowerHull (spatialSize spatialCoeff spatialSize_le_polynomial)

/-- The source response decays at a positive exponential rate at every
fixed epoch index. -/
def slopeExponent (k : ℕ) : ℝ := (1/8)*(1/4:ℝ)^k

def sourceSlope (k : ℕ) (t : ℝ) : ℝ := Real.exp (-slopeExponent k*t)

/-- A growing allowance absorbs the sum of diagonal increments while
remaining uniformly below one half. -/
def diagonalSlope (k : ℕ) : ℝ := (1-1/((k:ℝ)+2))/2

theorem slopeExponent_pos (k : ℕ) : 0 < slopeExponent k := by unfold slopeExponent; positivity

theorem slopeExponent_succ (k : ℕ) : slopeExponent (k+1) = slopeExponent k/4 := by
  unfold slopeExponent
  rw [pow_succ]
  ring

theorem slopeExponent_le (k : ℕ) : slopeExponent k ≤ 1/8 := by
  unfold slopeExponent
  exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

theorem sourceSlope_pos (k : ℕ) (t : ℝ) : 0 < sourceSlope k t := Real.exp_pos _

theorem sourceSlope_le_one (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : sourceSlope k t ≤ 1 := by
  unfold sourceSlope
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (slopeExponent_pos k).le) ht)

theorem diagonalSlope_pos (k : ℕ) : 0 < diagonalSlope k := by
  unfold diagonalSlope
  have h : 1/((k:ℝ)+2) < 1 := (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  linarith only [h]

theorem diagonalSlope_le_half (k : ℕ) : diagonalSlope k ≤ 1/2 := by
  unfold diagonalSlope
  linarith only [show 0 ≤ 1/((k:ℝ)+2) by positivity]


private theorem weight_coeff_le (k : ℕ) : (coefficients k).2 ≤ slopeExponent k := by
  induction k with
  | zero => norm_num [coefficients,slopeExponent]
  | succ k ih =>
    rw [slopeExponent_succ,coefficients]
    dsimp only
    linarith only [ih,(slopeExponent_pos k).le]

private theorem rotations_le_slope (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (rotations (initialWeight k t):ℝ) ≤ slopeExponent k*t/64 := by
  have nonneg : 0 ≤ initialWeight k t := mul_nonneg (coefficients_pos k).2.le ht
  refine (Nat.floor_le (by positivity : 0 ≤ initialWeight k t/64)).trans ?_
  unfold initialWeight
  linarith only [mul_le_mul_of_nonneg_right (weight_coeff_le k) ht]

private theorem pow_two_le_exp (n : ℕ) : (2:ℝ)^n ≤ Real.exp (n:ℝ) := by
  have h : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  rw [show (n:ℝ)=(n:ℝ)*1 by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) h _


/-- The next source allowance pays the physical handoff response, including
the exponential upper bound on the number of error transports. -/
theorem sourceSlope_exp_handoff (k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (cold : 6 ≤ slopeExponent k*t) :
    (3*Real.exp (initialWeight k t/64)+1)*sourceSlope k t ≤ sourceSlope (k+1) t := by
  let x := slopeExponent k*t
  have x0 : 0 ≤ x := mul_nonneg (slopeExponent_pos k).le ht
  have weight : initialWeight k t/64 ≤ x/64 := by
    unfold initialWeight x
    linarith only [mul_le_mul_of_nonneg_right (weight_coeff_le k) ht]
  have eN : Real.exp (initialWeight k t/64) ≤ Real.exp (x/64) := Real.exp_le_exp.mpr weight
  have four : (4:ℝ) ≤ Real.exp (x/2) := by
    linarith only [cold,Real.add_one_le_exp (x/2)]
  have ν0 : 0 ≤ initialWeight k t := mul_nonneg (coefficients_pos k).2.le ht
  have one : 1 ≤ Real.exp (initialWeight k t/64) := Real.one_le_exp (by positivity)
  have inp : sourceSlope k t = Real.exp (-x) := by unfold sourceSlope x; rw [neg_mul]
  have out : sourceSlope (k+1) t = Real.exp (-x/4) := by
    unfold sourceSlope
    rw [slopeExponent_succ]
    congr 1
    unfold x
    ring
  rw [inp]
  calc
    _ ≤ (4*Real.exp (initialWeight k t/64))*Real.exp (-x) :=
      mul_le_mul_of_nonneg_right (by linarith only [one]) (Real.exp_pos _).le
    _ ≤ (Real.exp (x/2)*Real.exp (x/64))*Real.exp (-x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul four eN (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [out,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      linarith only [x0]

theorem sourceSlope_handoff (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (cold : 6 ≤ slopeExponent k*t) :
    (3*(2:ℝ)^rotations (initialWeight k t)+1)*sourceSlope k t ≤ sourceSlope (k+1) t := by
  have ν0 : 0 ≤ initialWeight k t := mul_nonneg (coefficients_pos k).2.le ht
  have j : (rotations (initialWeight k t):ℝ) ≤ initialWeight k t/64 := Nat.floor_le (by positivity)
  have grow := (pow_two_le_exp (rotations (initialWeight k t))).trans (Real.exp_le_exp.mpr j)
  refine (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left grow (by norm_num : (0:ℝ) ≤ 3)) le_rfl) (sourceSlope_pos k t).le).trans
    (sourceSlope_exp_handoff k ht cold)

/-- The difference between successive diagonal allowances is positive. -/
def diagonalMargin (k : ℕ) : ℝ := 1/(2*(((k:ℝ)+2)*((k:ℝ)+3)))

theorem diagonalMargin_pos (k : ℕ) : 0 < diagonalMargin k := by unfold diagonalMargin; positivity

theorem diagonalSlope_succ (k : ℕ) : diagonalSlope (k+1) = diagonalSlope k+diagonalMargin k := by
  unfold diagonalSlope diagonalMargin
  push_cast
  have p : (k:ℝ)+2 ≠ 0 := by positivity
  have q : (k:ℝ)+3 ≠ 0 := by positivity
  rw [show (k:ℝ)+1+2 = (k:ℝ)+3 by ring]
  field_simp
  ring

/-- The sum of the new diagonal slopes is paid by the increasing diagonal
allowance. Only the cold threshold depends on the epoch index. -/
theorem diagonalSlope_handoff (k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (cold : 2/(slopeExponent k*diagonalMargin k) ≤ t) :
    diagonalSlope k+(rotations (initialWeight k t):ℝ)*sourceSlope k t ≤ diagonalSlope (k+1) := by
  let x := slopeExponent k*t
  let D := diagonalMargin k
  have x0 : 0 ≤ x := mul_nonneg (slopeExponent_pos k).le ht
  have Dp : 0 < D := diagonalMargin_pos k
  have ct : 2 ≤ t*(slopeExponent k*D) :=
    (div_le_iff₀ (mul_pos (slopeExponent_pos k) Dp)).mp cold
  have large : 1/D ≤ Real.exp (x/2) := by
    have e : 1/D ≤ x/2 := by
      apply (div_le_iff₀ Dp).mpr
      unfold x
      linarith only [ct]
    linarith only [e,Real.add_one_le_exp (x/2)]
  have ex : Real.exp (-x/2) ≤ D := by
    rw [show -x/2 = -(x/2) by ring,Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
    simpa only [mul_comm] using (div_le_iff₀ Dp).mp large
  have count : (rotations (initialWeight k t):ℝ) ≤ Real.exp (x/2) := by
    have bill : (rotations (initialWeight k t):ℝ) ≤ x/64 := rotations_le_slope k ht
    linarith only [bill,x0,Real.add_one_le_exp (x/2)]
  have inp : sourceSlope k t = Real.exp (-x) := by unfold sourceSlope x; rw [neg_mul]
  rw [diagonalSlope_succ,inp]
  apply add_le_add le_rfl
  change (rotations (initialWeight k t):ℝ)*Real.exp (-x) ≤ D
  calc
    _ ≤ Real.exp (x/2)*Real.exp (-x) := mul_le_mul_of_nonneg_right count (Real.exp_pos _).le
    _ = Real.exp (-x/2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ D := ex

/-- The side costs in the frozen epoch's field response, with explicit
margin for the inherited diagonal and the next source. -/
theorem eventually_response_room (k : ℕ) : ∀ᶠ t : ℝ in atTop,
    let A := exponent k t
    let N := rotations (initialWeight k t)
    (4+16*(2*(spatialSize t k:ℝ)+1) ≤ Real.exp (A/16)) ∧
    (Real.exp (-A/8) ≤ sourceSlope k t) ∧ sourceSlope k t ≤ 1 ∧
    (3*Real.exp (initialWeight k t/64)+1)*sourceSlope k t ≤ sourceSlope (k+1) t ∧
    (3*(2:ℝ)^N+1)*sourceSlope k t ≤ sourceSlope (k+1) t ∧
    diagonalSlope k+(N:ℝ)*sourceSlope k t ≤ diagonalSlope (k+1) := by
  have a := (coefficients_pos k).1
  have σ := slopeExponent_pos k
  filter_upwards [eventually_ge_atTop (2000000:ℝ),
    eventually_ge_atTop ((512*spatialCoeff k+304)/(coefficients k).1),
    eventually_ge_atTop (6/slopeExponent k),
    eventually_ge_atTop (2/(slopeExponent k*diagonalMargin k))] with t ht expRoom slopeRoom diagRoom
  intro A N
  have t0 : 0 ≤ t := by linarith only [ht]
  have t1 : 1 ≤ t := by linarith only [ht]
  have p : 1 ≤ t^(k+1) := one_le_pow₀ t1
  have budget : 512*spatialCoeff k+304 ≤ (coefficients k).1*t := by
    simpa only [mul_comm] using (div_le_iff₀ a).mp expRoom
  have exponentEq : A = ((coefficients k).1*t)*t^(k+1) := by
    change exponent k t = _
    unfold exponent
    rw [show k+2=k+1+1 by omega,pow_succ]
    ring
  have big : (512*spatialCoeff k+304)*t^(k+1) ≤ A := by
    rw [exponentEq]
    exact mul_le_mul_of_nonneg_right budget (zero_le_one.trans p)
  have cPos : 0 ≤ spatialCoeff k := by
    have cc := spatialSize_le_polynomial ht k
    exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans cc) (pow_pos (by linarith only [ht]) _)
  have aGe : t ≤ A := by
    have cGe : (1:ℝ) ≤ (coefficients k).1*t := by linarith only [budget,cPos]
    have p2 : t ≤ t^(k+1) := by
      rw [pow_succ]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ t1 : 1 ≤ t^k) t0
    rw [exponentEq]
    exact p2.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right cGe (zero_le_one.trans p))
  have sroom : 6 ≤ slopeExponent k*t := by simpa only [mul_comm] using (div_le_iff₀ σ).mp slopeRoom
  refine ⟨?_,?_,sourceSlope_le_one k t0,sourceSlope_exp_handoff k t0 sroom,
    sourceSlope_handoff k t0 sroom,diagonalSlope_handoff k t0 diagRoom⟩
  · linarith only [big,p,spatialSize_le_polynomial ht k,Real.add_one_le_exp (A/16)]
  · unfold sourceSlope
    apply Real.exp_le_exp.mpr
    have bill := mul_le_mul_of_nonneg_right (slopeExponent_le k) t0
    linarith only [bill,aGe]

theorem bare_source_zero (t : ℝ) : sourceRate 0 t = Real.exp (-t/2) := by
  unfold sourceRate
  norm_num
  ring

/-- The source and accumulated error from the actual bare run fit the
initial frozen-epoch source allowance, and its diagonal fits `1/4`. -/
theorem bare_handoff_response {t : ℝ} (cold : 16 ≤ t) (n : ℕ) (depth : (n:ℝ) ≤ t/2048) :
    (n:ℝ)*sourceRate 0 t ≤ diagonalSlope 0 ∧ sourceRate n t+errorSlope n t ≤ sourceSlope 0 t := by
  have t0 : 0 ≤ t := by linarith only [cold]
  have a : (n:ℝ) ≤ Real.exp (t/4) := by linarith only [depth,t0,Real.add_one_le_exp (t/4)]
  have aa : Real.exp (-t/4) ≤ 1/4 := by
    rw [show -t/4= -(t/4) by ring,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [cold,Real.add_one_le_exp (t/4)])
  have two : (2:ℝ) ≤ Real.exp (t/8) := by linarith only [cold,Real.add_one_le_exp (t/8)]
  have exponentPrice := (pow_two_le_exp n).trans (Real.exp_le_exp.mpr depth)
  constructor
  · rw [bare_source_zero]
    calc
      _ ≤ Real.exp (t/4)*Real.exp (-t/2) := mul_le_mul_of_nonneg_right a (Real.exp_pos _).le
      _ = Real.exp (-t/4) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ diagonalSlope 0 := by norm_num [diagonalSlope]; exact aa
  · calc
      _ ≤ sourceRate 0 t+errorSlope n t := add_le_add (sourceRate_le t0 n) le_rfl
      _ ≤ 2*(2:ℝ)^n*sourceRate 0 t := by
        unfold errorSlope
        linarith only [sourceSlope_pos 0 t,show 0 ≤ sourceRate 0 t from (Real.exp_pos _).le]
      _ ≤ (Real.exp (t/8)*Real.exp (t/2048))*sourceRate 0 t :=
        mul_le_mul_of_nonneg_right (mul_le_mul two exponentPrice (by positivity) (by positivity)) (Real.exp_pos _).le
      _ ≤ sourceSlope 0 t := by
        rw [bare_source_zero,← Real.exp_add,← Real.exp_add]
        unfold sourceSlope slopeExponent
        norm_num
        linarith only [t0]

end ImbrieModel.Multiscale.LogPower
