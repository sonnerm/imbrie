import imbrie.FiniteOrderHull

/-! # Linear orders for additive test widths -/

noncomputable section
open Filter MeasureTheory
open BoundedMBL BoundedMBL.Multiscale
open scoped ENNReal

namespace ImbrieModel.Multiscale.LogSquaredSchedule

/-- The support width at order `n`, before the fixed padding in the gap test. -/
def width (n : ℕ) : ℕ := 2*n-1

/-- The terminal radius in the bare-reference settlement. -/
def radius (n : ℕ) : ℕ := width n + max (width n) 2

/-- A common slope that pays for the bare test, terminal hull, and dilution. -/
def rate (κ : ℝ) : ℝ := min (1/2000000) (1/(80*(1+4*κ)))

def last (κ t : ℝ) : ℕ := ⌊rate κ*t⌋₊

theorem last_one (t : ℝ) : last 1 t = ⌊t/2000000⌋₊ := by
  unfold last rate
  norm_num [min_def]
  congr 1
  ring

private def densityLog (P : DisorderLaw) : ℝ := Real.log (max 1 (P.densityBound:ℝ))

private theorem densityLog_nonneg (P : DisorderLaw) : 0 ≤ densityLog P :=
  Real.log_nonneg (le_max_left ..)

private theorem logTwo_le : Real.log 2 ≤ 1 := by
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem count_bound (P : DisorderLaw) (w d : ℕ) :
    Real.log (max 1 (((2*d+1:ℕ):ℝ)*FiniteScaleHull.trialCount P w)) ≤
      24*((w:ℝ)+d+1)+densityLog P := by
  have lw := Nat.cast_nonneg (α:=ℝ) w
  have ld := Nat.cast_nonneg (α:=ℝ) d
  let Q : ℝ := (4:ℝ)^(2*(w+2))
  have one : 1 ≤ Q := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)
  have q : Q ≤ Real.exp (4*((w:ℝ)+2)) := by
    have logFour : Real.log 4 ≤ 2 := by
      rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
      norm_num at *
      linarith only [logTwo_le]
    calc
      Q = Real.exp (((2*(w+2):ℕ):ℝ)*Real.log 4) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        exact (mul_le_mul_of_nonneg_left logFour (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)
  have wt : ((2*(w+1)+1:ℕ):ℝ)*4+Q*(1+2*(w:ℝ)) ≤
      Real.exp (16*((w:ℝ)+1))*Real.exp (4*((w:ℝ)+2)) := by
    have expand := mul_le_mul_of_nonneg_left one
      (show 0 ≤ ((2*(w+1)+1:ℕ):ℝ)*4 by positivity)
    have lin : ((2*(w+1)+1:ℕ):ℝ)*4+(1+2*(w:ℝ)) ≤ Real.exp (16*((w:ℝ)+1)) := by
      push_cast
      linarith only [Real.add_one_le_exp (16*((w:ℝ)+1)), lw]
    calc
      _ ≤ (((2*(w+1)+1:ℕ):ℝ)*4+(1+2*(w:ℝ)))*Q := by
        rw [add_mul, mul_comm (1+2*(w:ℝ)) Q]
        exact add_le_add (by simpa only [mul_one] using expand) le_rfl
      _ ≤ _ := mul_le_mul lin q (le_trans zero_le_one one) (Real.exp_pos _).le
  have pad : ((2*d+1:ℕ):ℝ) ≤ Real.exp (2*(d:ℝ)) := by
    push_cast
    exact Real.add_one_le_exp _
  have density : (P.densityBound:ℝ) ≤ Real.exp (densityLog P) := by
    unfold densityLog
    rw [Real.exp_log (zero_lt_one.trans_le (le_max_left ..))]
    exact le_max_right ..
  have count : ((2*d+1:ℕ):ℝ)*FiniteScaleHull.trialCount P w ≤
      Real.exp (24*((w:ℝ)+d+1)+densityLog P) := by
    unfold FiniteScaleHull.trialCount
    change ((2*d+1:ℕ):ℝ)*(( _ + Q*(1+2*(w:ℝ)))*(P.densityBound:ℝ)) ≤ _
    apply (mul_le_mul pad (mul_le_mul wt density (by positivity) (by positivity))
      (by positivity) (by positivity)).trans
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [lw,ld])
  have rhs : 1 ≤ Real.exp (24*((w:ℝ)+d+1)+densityLog P) :=
    Real.one_le_exp (by linarith only [densityLog_nonneg P,lw,ld])
  simpa only [Real.log_exp] using
    Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 _)) (max_le rhs count)

private theorem hullThreshold_le (P : DisorderLaw) (w d : ℕ) :
    UniformHullCutoff.hullThreshold P 1 w d ≤ 108000*((w:ℝ)+d+1)+200*densityLog P := by
  have lw := Nat.cast_nonneg (α:=ℝ) w
  have ld := Nat.cast_nonneg (α:=ℝ) d
  have lP := densityLog_nonneg P
  have logCount := count_bound P w d
  have logTrial := count_bound P w 0
  simp only [Nat.mul_zero, zero_add, Nat.cast_one, one_mul, Nat.cast_zero, add_zero] at logTrial
  have pack (R : ℕ) : 400*((4*R+1:ℕ):ℝ)*Real.log 2 ≤ 400*((4*R+1:ℕ):ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left logTwo_le (by positivity :
      0 ≤ (400:ℝ)*((4*R+1:ℕ):ℝ))
  have paddedPack := pack (w+2+d)
  have trialPack := pack (w+2)
  unfold UniformHullCutoff.hullThreshold FirstPaddedHull.threshold FiniteScaleHull.trialThreshold
  repeat' apply max_le
  all_goals push_cast at *
  all_goals linarith only [lw,ld,lP,logCount,logTrial,paddedPack,trialPack]

private theorem radius_le {n : ℕ} (hn : 1 ≤ n) : radius n ≤ 4*n := by
  unfold radius width
  omega

private theorem terminalThreshold_le (P : DisorderLaw) {n : ℕ} (hn : 1 ≤ n) :
    FiniteOrderHull.threshold P (width n) (radius n) ≤ 864000*(n:ℝ)+200*densityLog P := by
  have hw : width n ≤ 2*n := by unfold width; omega
  have r := radius_le hn
  have hsum : width n + 1 + radius n + 1 ≤ 8*n := by omega
  have cast : (width n:ℝ)+1+(radius n:ℝ)+1 ≤ 8*(n:ℝ) := by exact_mod_cast hsum
  unfold FiniteOrderHull.threshold
  apply max_le
  · have := densityLog_nonneg P
    positivity
  · refine (hullThreshold_le P (width n + 1) (radius n)).trans ?_
    push_cast
    linarith only [cast]

private theorem diluteThreshold_le {κ ℓ : ℝ} (hκ : 0 ≤ κ) (hℓ : 1 ≤ ℓ) :
    UniformHullCutoff.diluteThreshold (1/16) κ ℓ ≤ 16*(1+4*κ)*ℓ := by
  have pos : 0 < ℓ := zero_lt_one.trans_le hℓ
  have logNonneg : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ
  have logLe : Real.log ℓ ≤ ℓ := (Real.log_le_sub_one_of_pos pos).trans (by linarith)
  have sqrtSquare : (Real.sqrt ℓ)^2 = ℓ := Real.sq_sqrt pos.le
  have logRoot := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr pos)
  rw [Real.log_sqrt pos.le] at logRoot
  have logSq : (Real.log ℓ)^2 ≤ 4*ℓ := by
    have square := pow_le_pow_left₀ logNonneg (show Real.log ℓ ≤ 2*Real.sqrt ℓ by linarith only [logRoot]) 2
    nlinarith only [square,sqrtSquare]
  have κlogSq := mul_le_mul_of_nonneg_left logSq hκ
  unfold UniformHullCutoff.diluteThreshold
  linarith only [logLe,κlogSq]

theorem rate_pos {κ : ℝ} (hκ : 0 ≤ κ) : 0 < rate κ := lt_min (by norm_num) (by positivity)

private theorem bare_count_bound (P : DisorderLaw) (w : ℕ) :
    (4:ℝ)^(2*(w+2))*(P.densityBound:ℝ) ≤
      Real.exp (24*((w:ℝ)+1)+densityLog P) := by
  have bound := count_bound P w 0
  simp only [Nat.mul_zero,zero_add,Nat.cast_one,one_mul,Nat.cast_zero,add_zero] at bound
  have small : (4:ℝ)^(2*(w+2))*(P.densityBound:ℝ) ≤ FiniteScaleHull.trialCount P w := by
    unfold FiniteScaleHull.trialCount
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ (4:ℝ)^(2*(w+2))*(1+2*(w:ℝ)) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (show (1:ℝ) ≤ 1+2*(w:ℝ) from le_add_of_nonneg_right (by positivity)) (by positivity : 0 ≤ (4:ℝ)^(2*(w+2)))
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  refine small.trans ((le_max_right 1 _).trans ?_)
  calc
    _ = Real.exp (Real.log (max 1 (FiniteScaleHull.trialCount P w))) :=
      (Real.exp_log (zero_lt_one.trans_le (le_max_left ..))).symm
    _ ≤ _ := Real.exp_le_exp.mpr bound

/-- At the same linear orders the actual bare-window marks are dilute. -/
theorem eventually_marks_density (P : DisorderLaw) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∀ᶠ t : ℝ in atTop, ∀ (n : ℕ), 1 ≤ n → n ≤ last κ t →
      ∀ (o : ℤ) (L : ℕ) (i : Fin L),
        law P {ω | i ∈ FiniteOrderHull.marks (width n) t o L ω} ≤
          ENNReal.ofReal (Real.exp (-t/16)) := by
  classical
  filter_upwards [eventually_ge_atTop (400*densityLog P)] with t ht
  have ht0 : 0 ≤ t := (mul_nonneg (by norm_num) (densityLog_nonneg P)).trans ht
  intro n hn cap o L i
  let w := width n
  have nLe : (n:ℝ) ≤ (1/2000000)*t :=
    ((Nat.cast_le.mpr cap).trans (Nat.floor_le (mul_nonneg (rate_pos hκ).le ht0))).trans
      (mul_le_mul_of_nonneg_right (min_le_left ..) ht0)
  have wLe : (w:ℝ)+1 ≤ 2*(n:ℝ) := by
    have : w+1 ≤ 2*n := by dsimp [w,width]; omega
    exact_mod_cast this
  have cover : {ω | i ∈ FiniteOrderHull.marks w t o L ω} ⊆
      FiniteScaleHull.chunk o i.val (w+2) ⁻¹'
        FiniteScaleHull.gapTest (w+2) (Real.exp (-t/8)) := by
    intro ω hi
    change i ∈ FiniteOrderHull.marks w t o L ω at hi
    obtain ⟨j,hj,fail⟩ := (Finset.mem_filter.mp hi).2
    exact FiniteOrderHull.gapTest_embed (Nat.add_le_add_right hj 2) o i.val ω fail
  refine (measure_mono cover).trans ((FiniteScaleHull.gapTest_price P (w+2) i.val o _).trans ?_)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.exp (24*((w:ℝ)+1)+densityLog P)*Real.exp (-t/8) :=
      mul_le_mul_of_nonneg_right (bare_count_bound P w) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [ht,ht0,wLe,nLe])

/-- Both thresholds hold throughout the prefix of additive widths at small coupling. -/
theorem eventually_thresholds (P : DisorderLaw) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∀ᶠ t : ℝ in atTop, ∀ (n : ℕ), 1 ≤ n → n ≤ last κ t →
      FiniteOrderHull.threshold P (width n) (radius n) ≤ t ∧
      UniformHullCutoff.diluteThreshold (1/16) κ (1+(radius n:ℝ)) ≤ t := by
  filter_upwards [eventually_ge_atTop (400*densityLog P)] with t ht
  have ht0 : 0 ≤ t := (mul_nonneg (by norm_num) (densityLog_nonneg P)).trans ht
  intro n hn cap
  have cast : (n:ℝ) ≤ rate κ*t :=
    (Nat.cast_le.mpr cap).trans (Nat.floor_le (mul_nonneg (rate_pos hκ).le ht0))
  have hullCap := cast.trans (mul_le_mul_of_nonneg_right (min_le_left ..) ht0)
  have diluteCap := cast.trans (mul_le_mul_of_nonneg_right (min_le_right ..) ht0)
  constructor
  · exact (terminalThreshold_le P hn).trans (by linarith only [hullCap,ht,ht0])
  · have r := radius_le hn
    have l : 1+radius n ≤ 5*n := by omega
    have length : (1:ℝ)+(radius n:ℝ) ≤ 5*(n:ℝ) := by exact_mod_cast l
    have cpos : 0 < 80*(1+4*κ) := by positivity
    calc
      _ ≤ 16*(1+4*κ)*(1+(radius n:ℝ)) :=
        diluteThreshold_le hκ (le_add_of_nonneg_right (Nat.cast_nonneg _))
      _ ≤ 16*(1+4*κ)*(5*(n:ℝ)) := mul_le_mul_of_nonneg_left length (by positivity)
      _ = (n:ℝ)*(80*(1+4*κ)) := by ring
      _ ≤ t := (le_div_iff₀ cpos).mp (by simpa only [one_div, inv_mul_eq_div] using diluteCap)

/-- The actual bare-window density pays for the terminal length with the
prescribed log-squared weight. -/
theorem eventually_dilute (P : DisorderLaw) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∀ᶠ t : ℝ in atTop, ∀ (n : ℕ), 1 ≤ n → n ≤ last κ t →
      ∀ (o : ℤ) (L : ℕ) (i : Fin L),
        let ℓ : ℝ := 1+(radius n:ℝ)
        (law P {ω | i ∈ FiniteOrderHull.marks (width n) t o L ω}).toReal *
          ℓ * Real.exp (κ*(Real.log ℓ)^2) ≤ 1 := by
  filter_upwards [eventually_thresholds P hκ, eventually_marks_density P hκ] with t thresholds marks
  intro n hn cap o L i ℓ
  have density := ENNReal.toReal_mono ENNReal.ofReal_ne_top (marks n hn cap o L i)
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at density
  exact UniformHullCutoff.dilute_bound (by norm_num) (by dsimp [ℓ]; positivity)
    (thresholds n hn cap).2 (by convert density using 2; ring)

theorem eventually_hull (P : DisorderLaw) :
    ∀ᶠ t : ℝ in atTop, ∀ n : ℕ, 1 ≤ n → n ≤ ⌊t/2000000⌋₊ →
      FiniteOrderHull.threshold P (width n) (radius n) ≤ t := by
  filter_upwards [eventually_thresholds P (κ:=1) zero_le_one] with t valid
  intro n hn cap
  exact (valid n hn (by simpa only [last_one] using cap)).1

theorem eventually_linear {κ : ℝ} (hκ : 0 ≤ κ) :
    ∀ᶠ t : ℝ in atTop, (rate κ/2)*t ≤ (last κ t:ℝ) := by
  have pos := rate_pos hκ
  filter_upwards [eventually_ge_atTop (2/rate κ)] with t ht
  have room := (div_le_iff₀ pos).mp ht
  have floor := Nat.lt_floor_add_one (rate κ*t)
  unfold last
  nlinarith only [room,floor]

end ImbrieModel.Multiscale.LogSquaredSchedule
