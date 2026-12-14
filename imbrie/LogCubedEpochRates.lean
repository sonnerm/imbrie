import imbrie.LogCubedHullRates
import imbrie.LogSquaredSchedule

/-! # Fixed-floor epoch arithmetic for a weighted log-power remainder -/

noncomputable section
open Filter MeasureTheory MBL BoundedMBL BoundedMBL.Multiscale
open scoped Classical ENNReal BigOperators

namespace ImbrieModel.Multiscale.LogCubedEpochRates

/-- A positive mass exponent `A` means an input mass `exp (-A)`. -/
def gapFloor (A : ℝ) : ℝ := Real.exp (-A/2)

def width (A : ℝ) : ℕ := ⌊A/32⌋₊

def rotations (ν : ℝ) : ℕ := ⌊ν/64⌋₊

def weight (ν : ℝ) (j : ℕ) : ℝ := ν-16*(j:ℝ)

def errorWeight (ν : ℝ) (j : ℕ) : ℝ := weight ν j-ν/4

def mass (A : ℝ) (j : ℕ) : ℝ := Real.exp (-(1+(j:ℝ)/8)*A)

def generatorMass (A : ℝ) (j : ℕ) : ℝ := Real.exp (-(3/8+(j:ℝ)/8)*A)

/-- The finite padded-support generator price spends half the input
exponent on the inverse gap and one eighth on the collar and its count. -/
theorem generator_budget {A ν : ℝ} {d : ℕ} (j : ℕ)
    (radius : 2*ν*(d:ℝ) ≤ A/16) (centers : 4*(2*(d:ℝ)+1) ≤ Real.exp (A/16)) :
    4*(2*(d:ℝ)+1)*Real.exp (2*ν*(d:ℝ))*mass A j/gapFloor A ≤ generatorMass A j := by
  calc
    _ ≤ Real.exp (A/16)*Real.exp (A/16)*mass A j/gapFloor A := by
      refine div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact mul_le_mul centers (Real.exp_le_exp.mpr radius) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = _ := by
      unfold mass gapFloor generatorMass
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_sub]
      congr 1
      ring

/-- The already frozen diagonal is excluded from the interaction entering
the Lie correction. When the other terms have weight-one budget at most
`6 exp (-A)`, including the reserve created within the epoch, the remaining
scalar factors are small enough to gain one eighth of `A` at each step. -/
theorem correction_budget {A q b : ℝ} (cold : 288 ≤ A) (j : ℕ)
    (q0 : 0 ≤ q) (qle : q ≤ generatorMass A j) (half : q ≤ 1/2)
    (b0 : 0 ≤ b) (bulk : b ≤ 6*Real.exp (-A)) :
    (b+2*b)*q/(1-q) ≤ mass A (j+1) := by
  have den : 0 < 1-q := by linarith only [half]
  have loss : (36:ℝ) ≤ Real.exp (A/4) := by linarith only [cold,Real.add_one_le_exp (A/4)]
  calc
    _ ≤ 6*b*q := by
      apply (div_le_iff₀ den).mpr
      have h := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2*(1-q) by linarith only [half])
        (show 0 ≤ 3*b*q by positivity)
      nlinarith only [h]
    _ ≤ 36*Real.exp (-A)*generatorMass A j := by
      have h := mul_le_mul (mul_le_mul_of_nonneg_left bulk (by norm_num : (0:ℝ) ≤ 6))
        qle q0 (by positivity)
      simpa only [← mul_assoc,show (6:ℝ)*6=36 by norm_num] using h
    _ ≤ Real.exp (A/4)*Real.exp (-A)*generatorMass A j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right loss (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = _ := by
      unfold generatorMass mass
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      push_cast
      ring

/-- Rounding preserves a fixed fraction of the window exponent. -/
theorem width_bounds {A : ℝ} (cold : 64 ≤ A) : A/64 ≤ (width A:ℝ) ∧ (width A:ℝ) ≤ A/32 := by
  unfold width
  exact ⟨by linarith only [Nat.lt_floor_add_one (A/32),cold],Nat.floor_le (by linarith)⟩

/-- The factor four counts all ordered pairs of spin labels per site in
the padded window. The test can use this price throughout the epoch. -/
theorem window_budget {A : ℝ} (cold : 64 ≤ A) {d : ℕ} (radius : (d:ℝ) ≤ A/64) :
    (4:ℝ)^(width A+2*d)*gapFloor A ≤ Real.exp (-(3/8)*A) := by
  have logFour : Real.log 4 ≤ 2 := by
    have logTwo := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num at *
    linarith only [logTwo]
  have count : ((width A+2*d:ℕ):ℝ) ≤ A/16 := by
    push_cast
    linarith only [(width_bounds cold).2,radius]
  have base : (4:ℝ)^(width A+2*d) ≤ Real.exp (A/8) := by
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 4),← Real.exp_nat_mul,Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left logFour (Nat.cast_nonneg (width A+2*d))
    linarith only [h,count]
  calc
    _ ≤ Real.exp (A/8)*gapFloor A := mul_le_mul_of_nonneg_right base (Real.exp_pos _).le
    _ = _ := by unfold gapFloor; rw [← Real.exp_add]; congr 1; ring

/-- Price a fixed-floor anchored gap test at the original raw mark density. -/
theorem fixed_floor_mark_price (P : DisorderLaw) {A t : ℝ} (hA : 64 ≤ A) (comp : t ≤ 5*A)
    {d : ℕ} (hd : (d:ℝ) ≤ A/64) (density : 2*(P.densityBound:ℝ) ≤ Real.exp (A/16)) :
    (4:ℝ≥0∞)^(width A+2*d)*
      ((2*(P.densityBound:ℝ≥0∞))*ENNReal.ofReal (gapFloor A)) ≤ ENNReal.ofReal (Real.exp (-t/16)) := by
  have dCast : (2*(P.densityBound:ℝ≥0∞)) = ENNReal.ofReal (2*(P.densityBound:ℝ)) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_coe_nnreal]
    norm_num
  rw [dCast,show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (2*(P.densityBound:ℝ))*((4:ℝ)^(width A+2*d)*gapFloor A) := by ring
    _ ≤ Real.exp (A/16)*Real.exp (-(3/8)*A) := by
      exact mul_le_mul density (window_budget hA hd) (by unfold gapFloor; positivity) (by positivity)
    _ ≤ _ := by rw [← Real.exp_add,Real.exp_le_exp]; linarith only [comp]


/-- Losing sixteen units per rotation preserves working weights for both
the active terms and the transported discarded interaction. -/
theorem weights {ν : ℝ} (hν : 0 ≤ ν) {j : ℕ} (hj : j ≤ rotations ν) :
    3*ν/4 ≤ weight ν j ∧ ν/2 ≤ errorWeight ν j ∧ weight ν j ≤ ν := by
  have count : (j:ℝ) ≤ ν/64 := (Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity))
  unfold errorWeight weight
  constructor
  · linarith only [count]
  constructor
  · linarith only [count]
  · linarith only [Nat.cast_nonneg (α := ℝ) j]

/-- With a weight gap of one quarter the initial rate, every discarded tail
has this bound at the transported error weight. This is the scalar part
of discarding a term wider than the epoch window. -/
theorem discard_budget {A ν : ℝ} (hν : 0 ≤ ν) (cold : 64 ≤ A) :
    Real.exp (-(ν/4)*(width A:ℝ)) ≤ Real.exp (-ν*A/256) := by
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (width_bounds cold).1 (show 0 ≤ ν/4 by positivity)
  linarith only [h]

/-- Even after rounding, the final active mass and the sum of discarded
prices fit the next log-power exponent. -/
theorem terminal_budget {A ν : ℝ} (hν : 0 ≤ ν) (cold : 64 ≤ A) :
    mass A (rotations ν)+(rotations ν:ℝ)*Real.exp (-ν*A/256) ≤ Real.exp (-ν*A/1024) := by
  have A0 : 0 ≤ A := by linarith only [cold]
  have rn := Nat.cast_nonneg (α := ℝ) (rotations ν)
  have rounding : ν/64 < (rotations ν:ℝ)+1 := Nat.lt_floor_add_one _
  have upper : (rotations ν:ℝ) ≤ ν/64 := Nat.floor_le (by positivity)
  have last : mass A (rotations ν) ≤ Real.exp (-ν*A/512) := by
    unfold mass
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right rounding.le A0
    linarith only [h,A0]
  have discard : Real.exp (-ν*A/256) ≤ Real.exp (-ν*A/512) := by
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hν A0])
  have count : 1+(rotations ν:ℝ) ≤ Real.exp (ν*A/1024) := by
    have h := mul_le_mul_of_nonneg_left cold hν
    linarith only [upper,h,hν,Real.add_one_le_exp (ν*A/1024)]
  calc
    _ ≤ Real.exp (-ν*A/512)+(rotations ν:ℝ)*Real.exp (-ν*A/512) :=
      add_le_add last (mul_le_mul_of_nonneg_left discard rn)
    _ = (1+(rotations ν:ℝ))*Real.exp (-ν*A/512) := by ring
    _ ≤ Real.exp (ν*A/1024)*Real.exp (-ν*A/512) := mul_le_mul_of_nonneg_right count (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring


/-- The active masses form a geometric series with ratio at most one fourth. -/
theorem mass_sum_le {A : ℝ} (cold : 24 ≤ A) (N : ℕ) :
    ∑ j ∈ Finset.range N, mass A j ≤ (4/3)*Real.exp (-A) := by
  let q := Real.exp (-A/8)
  have q0 : 0 ≤ q := (Real.exp_pos _).le
  have quarter : q ≤ 1/4 := by
    unfold q
    rw [show -A/8 = -(A/8) by ring,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [cold,Real.add_one_le_exp (A/8)])
  have lt : q < 1 := by linarith only [quarter]
  have m (j : ℕ) : mass A j = Real.exp (-A)*q^j := by
    unfold mass q
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    ring
  calc
    _ = Real.exp (-A) * ∑ j ∈ Finset.range N, q^j := by simp only [m,Finset.mul_sum]
    _ ≤ Real.exp (-A)*(1-q)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [← tsum_geometric_of_lt_one q0 lt]
      exact (summable_geometric_of_lt_one q0 lt).sum_le_tsum _ (fun _ _ => by positivity)
    _ ≤ _ := by
      rw [mul_comm (4/3:ℝ)]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [← one_div,div_le_iff₀ (by linarith only [lt])]
      linarith only [quarter]

/-- The diagonal and reserve may use three copies of the mass series. Two
additional copies of the initial mass suffice for the active input. -/
theorem parked_mass_budget {A : ℝ} (cold : 24 ≤ A) (N : ℕ) :
    3*(∑ j ∈ Finset.range N, mass A j) ≤ 4*Real.exp (-A) ∧
      3*(∑ j ∈ Finset.range N, mass A j)+2*Real.exp (-A) ≤ 6*Real.exp (-A) := by
  have h := mass_sum_le cold N
  constructor <;> linarith only [h]

/-- The possible gap shift caused by the diagonal parked inside the epoch
fits below half its frozen floor on all tested supports. -/
theorem diagonal_drift_budget {A w : ℝ} (width : w ≤ A/32) :
    2*w*(4*Real.exp (-A)) ≤ gapFloor A/2 := by
  have e := Real.add_one_le_exp (A/2)
  calc
    _ ≤ (A/4)*Real.exp (-A) := by
      have b := mul_le_mul_of_nonneg_right width (Real.exp_pos (-A)).le
      linarith only [b]
    _ ≤ (Real.exp (A/2)/2)*Real.exp (-A) :=
      mul_le_mul_of_nonneg_right (by linarith only [e]) (Real.exp_pos (-A)).le
    _ = _ := by
      unfold gapFloor
      rw [div_mul_eq_mul_div,← Real.exp_add]
      congr 2
      ring

/-- Two-fold error transport per rotation accumulates geometrically. -/
theorem transport_geometric {C : ℝ} (err : ℕ → ℝ) (start : err 0 ≤ 0)
    (step : ∀ j, err (j+1) ≤ 2*err j+C) (j : ℕ) : err j ≤ ((2:ℝ)^j-1)*C := by
  induction j with
  | zero => simpa using start
  | succ j ih =>
    refine (step j).trans ?_
    rw [pow_succ]
    linarith only [ih]

/-- The final active mass and the fully amplified discarded error fit the
next epoch exponent even when each transport doubles the existing error. -/
theorem terminal_transport_budget {A ν : ℝ} (hν : 16 ≤ ν) (cold : 64 ≤ A) :
    mass A (rotations ν)+(2:ℝ)^rotations ν*Real.exp (-ν*A/256) ≤ Real.exp (-ν*A/1024) := by
  have A0 : 0 ≤ A := by linarith only [cold]
  have ν0 : 0 ≤ ν := by linarith only [hν]
  have rounding : ν/64 < (rotations ν:ℝ)+1 := Nat.lt_floor_add_one _
  have upper : (rotations ν:ℝ) ≤ ν/64 := Nat.floor_le (by positivity)
  have last : mass A (rotations ν) ≤ Real.exp (-ν*A/512) := by
    unfold mass
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right rounding.le A0
    linarith only [h,A0]
  have two : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have ex : (2:ℝ)^rotations ν ≤ Real.exp (rotations ν:ℝ) := by
    rw [show (rotations ν:ℝ) = (rotations ν:ℝ)*1 by ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) two _
  have amp : (2:ℝ)^rotations ν*Real.exp (-ν*A/256) ≤ Real.exp (-ν*A/512) := by
    refine (mul_le_mul_of_nonneg_right ex (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left cold ν0
    linarith only [upper,h,ν0]
  have pay : (2:ℝ) ≤ Real.exp (ν*A/1024) := by
    have h := mul_le_mul_of_nonneg_left cold ν0
    linarith only [h,hν,Real.add_one_le_exp (ν*A/1024)]
  calc
    _ ≤ Real.exp (-ν*A/512)+Real.exp (-ν*A/512) := add_le_add last amp
    _ = 2*Real.exp (-ν*A/512) := by ring
    _ ≤ Real.exp (ν*A/1024)*Real.exp (-ν*A/512) := mul_le_mul_of_nonneg_right pay (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The next epoch can reuse the preceding terminal error weight. Its
working rate is reduced by `1024` between epochs, rather than inside a
single denominator test. This pays its entire inherited spin collar. -/
theorem next_collar {A ν : ℝ} (hν : 0 ≤ ν) (cold : 64 ≤ A) {d : ℕ}
    (radius : d ≤ width A) :
    2*(ν/1024)*(d:ℝ) ≤ (ν*A/1024)/16 ∧ ν/1024 ≤ errorWeight ν (rotations ν) := by
  have h := (Nat.cast_le.mpr radius).trans (width_bounds cold).2
  constructor
  · have bound := mul_le_mul_of_nonneg_left h (show 0 ≤ ν/1024 by positivity)
    linarith only [bound]
  · linarith only [(weights hν (le_rfl : rotations ν ≤ rotations ν)).2.1,hν]

/-- The width used by the attained bare run fits the epoch-2 collar budget,
even if one uses its full certified width rather than a sharper estimate. -/
theorem first_collar {t : ℝ} (cold : 2000000 ≤ t) :
    let d := max 2 (LogSquaredSchedule.width ⌊t/2000000⌋₊)
    (d:ℝ) ≤ t/1000000 ∧ 2*(t/1000000)*(d:ℝ) ≤ (t^2/4096000000)/16 := by
  intro d
  have t0 : 0 ≤ t := by linarith only [cold]
  have wn : (LogSquaredSchedule.width ⌊t/2000000⌋₊:ℝ) ≤ t/1000000 := by
    have h : LogSquaredSchedule.width ⌊t/2000000⌋₊ ≤ 2*⌊t/2000000⌋₊ := Nat.sub_le ..
    have hr : (LogSquaredSchedule.width ⌊t/2000000⌋₊:ℝ) ≤ 2*(⌊t/2000000⌋₊:ℝ) := by exact_mod_cast h
    have fl : (⌊t/2000000⌋₊:ℝ) ≤ t/2000000 := Nat.floor_le (by positivity)
    linarith only [hr,fl]
  have hd : (d:ℝ) ≤ t/1000000 := by
    dsimp only [d]
    rw [Nat.cast_max]
    exact max_le (by norm_num; linarith only [cold]) wn
  refine ⟨hd,?_⟩
  have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ t/1000000 by positivity)
  nlinarith only [h,sq_nonneg t]


/-- Epoch zero starts at the attained log-squared handoff. One epoch
increases the power by one and reduces the spatial-rate coefficient. -/
def coefficients : ℕ → ℝ × ℝ
  | 0 => (1/4096000000,1/1000000)
  | k+1 => (((coefficients k).2*(coefficients k).1)/1024,(coefficients k).2/1024)

def exponent (k : ℕ) (t : ℝ) : ℝ := (coefficients k).1*t^(k+2)

def initialWeight (k : ℕ) (t : ℝ) : ℝ := (coefficients k).2*t

theorem exponent_succ (k : ℕ) (t : ℝ) :
    exponent (k+1) t = initialWeight k t*exponent k t/1024 := by
  unfold exponent initialWeight
  rw [coefficients, show k+1+2 = k+2+1 by omega, pow_succ]
  ring

theorem initialWeight_succ (k : ℕ) (t : ℝ) :
    initialWeight (k+1) t = initialWeight k t/1024 := by
  unfold initialWeight
  rw [coefficients]
  ring

theorem coefficients_pos (k : ℕ) : 0 < (coefficients k).1 ∧ 0 < (coefficients k).2 := by
  induction k with
  | zero => norm_num [coefficients]
  | succ k ih =>
    obtain ⟨c,v⟩ := ih
    rw [coefficients]
    exact ⟨by dsimp only; positivity,by dsimp only; positivity⟩

/-- A previous collar of order `t^k` has lower-order entropy and center
count compared to a fixed positive input mass exponent of order `t^(k+1)`. -/
theorem width_room {c C t : ℝ} (ht : 1 ≤ t) (warm : 128*C+48 ≤ c*t)
    (k : ℕ) {d : ℕ} (size : (d:ℝ) ≤ C*t^k) :
    (d:ℝ) ≤ (c*t^(k+1))/64 ∧
      4*(2*(d:ℝ)+1) ≤ Real.exp (c*t^(k+1)/16) := by
  have tpow : 1 ≤ t^k := one_le_pow₀ ht
  have h := mul_le_mul_of_nonneg_right warm (zero_le_one.trans tpow)
  have e : (c*t)*t^k = c*t^(k+1) := by rw [pow_succ]; ring
  rw [e] at h
  constructor
  · linarith only [h,size,tpow]
  · linarith only [h,size,tpow,Real.add_one_le_exp (c*t^(k+1)/16)]

/-- The scale-by-scale scalar schedule preserves radius and count room for
any fixed positive epoch power. This theorem does not assume or assert a
physical iteration across the epochs. -/
theorem eventually_epoch_room (k : ℕ) : ∀ᶠ t : ℝ in atTop,
    let A := exponent k t
    let ν := initialWeight k t
    let inherited : ℕ := match k with
      | 0 => max 2 (LogSquaredSchedule.width ⌊t/2000000⌋₊)
      | j+1 => width (exponent j t)
    288 ≤ A ∧ 2048 ≤ ν ∧ (inherited:ℝ) ≤ A/64 ∧
      2*ν*(inherited:ℝ) ≤ A/16 ∧ 4*(2*(inherited:ℝ)+1) ≤ Real.exp (A/16) := by
  obtain ⟨cpos,vpos⟩ := coefficients_pos k
  have large : ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧ 288 ≤ exponent k t ∧ 2048 ≤ initialWeight k t := by
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (288/(coefficients k).1),
      eventually_ge_atTop (2048/(coefficients k).2)] with t ht ha hv
    have before : 288 ≤ (coefficients k).1*t := by
      simpa only [mul_comm] using (div_le_iff₀ cpos).mp ha
    have p : 1 ≤ t^(k+1) := one_le_pow₀ ht
    have cmp := mul_le_mul_of_nonneg_right p ((by positivity : 0 ≤ (coefficients k).1*t))
    refine ⟨ht,before.trans ?_,?_⟩
    · unfold exponent
      rw [show k+2 = k+1+1 by omega,pow_succ]
      nlinarith only [cmp]
    · unfold initialWeight
      simpa only [mul_comm] using (div_le_iff₀ vpos).mp hv
  cases k with
  | zero =>
    filter_upwards [large,eventually_ge_atTop (2000000:ℝ),eventually_ge_atTop (400000000000:ℝ)] with
      t ⟨ht,ha,hv⟩ ht' hb
    dsimp only
    have h := first_collar ht'
    have room := width_room ht (c := 1/4096000000) (C := 1/1000000)
      (by linarith only [hb]) 1 (d := max 2 (LogSquaredSchedule.width ⌊t/2000000⌋₊))
      (by simpa only [pow_one,one_div,mul_one,one_mul,div_eq_inv_mul] using h.1)
    refine ⟨ha,hv,?_,?_,?_⟩
    · simpa only [exponent,coefficients,zero_add,one_div,one_mul,mul_one,div_eq_inv_mul,mul_comm] using room.1
    · simpa only [initialWeight,exponent,coefficients,zero_add,one_div,one_mul,mul_one,div_eq_inv_mul,mul_comm] using h.2
    · simpa only [exponent,coefficients,zero_add,one_div,one_mul,mul_one,div_eq_inv_mul,mul_comm] using room.2
  | succ j =>
    obtain ⟨pc,pv⟩ := coefficients_pos j
    have prev : ∀ᶠ t : ℝ in atTop, 64 ≤ exponent j t ∧ 2048 ≤ initialWeight j t := by
      filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (64/(coefficients j).1),
        eventually_ge_atTop (2048/(coefficients j).2)] with t ht hc hv
      have before : 64 ≤ (coefficients j).1*t := by
        simpa only [mul_comm] using (div_le_iff₀ pc).mp hc
      have p : 1 ≤ t^(j+1) := one_le_pow₀ ht
      have cmp := mul_le_mul_of_nonneg_right p ((by positivity : 0 ≤ (coefficients j).1*t))
      refine ⟨before.trans ?_,?_⟩
      · unfold exponent
        rw [show j+2 = j+1+1 by omega,pow_succ]
        nlinarith only [cmp]
      · unfold initialWeight
        simpa only [mul_comm] using (div_le_iff₀ pv).mp hv
    filter_upwards [large,prev,eventually_ge_atTop ((128*((coefficients j).1/32)+48)/(coefficients (j+1)).1)] with
      t ⟨ht,ha,hv⟩ ⟨pa,pw⟩ hc
    dsimp only
    have p0 : 0 ≤ initialWeight j t := by linarith only [pw]
    have next := (next_collar p0 pa (le_rfl : width (exponent j t) ≤ width (exponent j t))).1
    rw [← initialWeight_succ,← exponent_succ] at next
    have size : (width (exponent j t):ℝ) ≤ ((coefficients j).1/32)*t^(j+2) :=
      (width_bounds pa).2.trans_eq (by unfold exponent; ring)
    have fee := width_room ht (by simpa only [mul_comm] using (div_le_iff₀ cpos).mp hc) _ size
    refine ⟨ha,hv,?_,next,?_⟩
    · change (width (exponent j t):ℝ) ≤ ((coefficients (j+1)).1*t^(j+1+2))/64
      simpa only [show j+2+1 = j+1+2 by omega] using fee.1
    · change 4*(2*(width (exponent j t):ℝ)+1) ≤ Real.exp (((coefficients (j+1)).1*t^(j+1+2))/16)
      simpa only [show j+2+1 = j+1+2 by omega] using fee.2


/-- Padding a local event at a known exponential price costs only the
number of original anchors in the padding. A square-logarithmic footprint
budget absorbs this count with a fixed fraction of the original exponent. -/
theorem pad_price {z : ℝ} (r d : ℕ) (cold : LogCubedHullRates.footprintCost (r+d) ≤ z/2) :
    ((2*d+1:ℕ):ℝ)*Real.exp (-z) ≤ Real.exp (-z/2) := by
  let B := 4*((r+d:ℕ):ℝ)+1
  have positive : 0 < ((2*d+1:ℕ):ℝ) := by positivity
  have h : ((2*d+1:ℕ):ℝ) ≤ B := by
    unfold B
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) r,Nat.cast_nonneg (α := ℝ) d]
  have room : Real.log B ≤ z/2 := by
    change 72*(1+(Real.log B)^2) ≤ z/2 at cold
    nlinarith only [cold,sq_nonneg (Real.log B),sq_nonneg (Real.log B-1/2)]
  rw [← Real.exp_log positive,← Real.exp_add,Real.exp_le_exp]
  linarith only [(Real.log_le_log positive h).trans room]

/-- A single enclosing bare chunk provides the certificate for every
inherited mark. The padded hull estimate thus survives enlargement to
polynomial epoch radii when the footprint budget is paid. -/
theorem law_padded_old_marks (P : DisorderLaw) {t : ℝ} (w d : ℕ)
    (size : ((w+2:ℕ):ℝ) ≤ t/1000) (density : 40*Real.log (max 1 (P.densityBound:ℝ)) ≤ t)
    (cold : LogCubedHullRates.footprintCost ((w+2)+d) ≤ t/32)
    (o : ℤ) {L : ℕ} (i : Fin L) (m : ℕ) :
    law P {ω | ∃ I ∈ contiguousComponents (pad d (FiniteOrderHull.marks w t o L ω)),
      NearHull i I ∧ m ≤ I.card} ≤
      ENNReal.ofReal ((10*Real.exp (9/2))*Real.exp (-(1/6)*(1+Real.log (1+(m:ℝ))^2))) := by
  let r := w+2
  let A := FiniteScaleHull.gapTest r (Real.exp (-t/8))
  have t0 : 0 ≤ t := by linarith only [size,Nat.cast_nonneg (α := ℝ) (w+2)]
  have logFour : Real.log 4 ≤ 2 := by
    have logTwo := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num at *
    linarith only [logTwo]
  have count : (4:ℝ)^(2*r) ≤ Real.exp (t/250) := by
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 4),← Real.exp_nat_mul,Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left logFour (Nat.cast_nonneg (2*r))
    push_cast at h ⊢
    dsimp only [r] at h ⊢
    push_cast at h size ⊢
    linarith only [h,size]
  let C := max 1 (P.densityBound:ℝ)
  have cp : 0 < C := zero_lt_one.trans_le (le_max_left ..)
  have boundρ : (P.densityBound:ℝ) ≤ Real.exp (t/40) := by
    refine (le_max_right 1 _).trans ?_
    rw [show max 1 (P.densityBound:ℝ) = Real.exp (Real.log C) from (Real.exp_log cp).symm]
    exact Real.exp_le_exp.mpr (by linarith only [density])
  have oldPrice (o : ℤ) (j : ℕ) : law P (FiniteScaleHull.chunk o j r ⁻¹' A) ≤
      ENNReal.ofReal (Real.exp (-t/16)) := by
    refine (FiniteScaleHull.gapTest_price P r j o _).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.exp (t/250)*(Real.exp (t/40)*Real.exp (-t/8)) :=
        mul_le_mul count (mul_le_mul_of_nonneg_right boundρ (Real.exp_pos _).le) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
        linarith only [t0]
  have padBudget : (2*d+1:ℕ)*ENNReal.ofReal (Real.exp (-t/16)) ≤
      ENNReal.ofReal (Real.exp (-t/32)) := by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [neg_div,show (t/16)/2 = t/32 by ring]
      using pad_price (z:=t/16) r d (by simpa only [show (t/16)/2 = t/32 by ring] using cold)
  apply LogCubedHullRates.law_padded P o _ A (FiniteScaleHull.measurable_gapTest ..) cold _ oldPrice (by simpa only [neg_div] using padBudget) _ i m
  intro ω j hit
  obtain ⟨x,hx,small⟩ := (Finset.mem_filter.mp hit).2
  exact FiniteOrderHull.gapTest_embed (Nat.add_le_add_right hx 2) o j.val ω small

end ImbrieModel.Multiscale.LogCubedEpochRates
