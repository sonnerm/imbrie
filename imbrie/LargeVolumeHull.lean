import imbrie.LargeVolumeDepth
import imbrie.LogPowerHullSchedule

/-! # Spatial and probability budgets uniform over the cheap depth -/

noncomputable section
open Filter MBL MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical ENNReal

namespace ImbrieModel.Multiscale.LogPower
open FiniteOrder LogPowerHull
open LogCubedEpochRates (exponent width gapFloor)

private theorem spatialCoeff_le (k : ℕ) : spatialCoeff k ≤ (32:ℝ)^(k+1) := by
  induction k with
  | zero => norm_num [spatialCoeff]
  | succ k ih =>
    rw [spatialCoeff,pow_succ]
    have h : (1:ℝ) ≤ 32^(k+1) := one_le_pow₀ (by norm_num)
    linarith only [ih,h]

theorem cheap_spatial_le_power {t : ℝ} (ht : 2000000 ≤ t) (k : ℕ) :
    (spatialSize t k:ℝ) ≤ (t^2)^(k+1) := by
  have t0 : 0 ≤ t := by linarith only [ht]
  have t32 : 0 ≤ t-32 := by linarith only [ht]
  calc
    _ ≤ spatialCoeff k*t^(k+1) := spatialSize_le_polynomial ht k
    _ ≤ (32:ℝ)^(k+1)*t^(k+1) :=
      mul_le_mul_of_nonneg_right (spatialCoeff_le k) (by positivity)
    _ = (32*t)^(k+1) := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by nlinarith only [mul_nonneg t0 t32]) _

/-- A common logarithmic bound for the hull footprint and response overhead. -/
theorem cheap_log_spatial_bound {t B : ℝ} (ht : 2000000 ≤ t) (hlog : 1 ≤ Real.log t)
    {k : ℕ} (hk : k ≤ cheapDepth t) (hB : 0 < B) (cap : B ≤ 52*(spatialSize t k:ℝ)) :
    Real.log B ≤ 5*Real.log t^2 := by
  have ht0 : 0 ≤ t := by linarith only [ht]
  have count : (k:ℝ) ≤ Real.log t :=
    (Nat.cast_le.mpr hk).trans (cheapDepth_le_log (by linarith only [ht]))
  have upper : B ≤ t^(2*(k+1)+1) := calc
    _ ≤ 52*(spatialSize t k:ℝ) := cap
    _ ≤ t*((t^2)^(k+1)) := mul_le_mul (by linarith only [ht])
      (cheap_spatial_le_power ht k) (by positivity) ht0
    _ = _ := by rw [← pow_mul,pow_succ]; ring
  have logs := Real.log_le_log hB upper
  rw [Real.log_pow] at logs
  push_cast at logs
  have log0 : 0 ≤ Real.log t := by linarith only [hlog]
  have coeff : 2*((k:ℝ)+1)+1 ≤ 5*Real.log t := by linarith only [count,hlog]
  nlinarith only [logs,mul_le_mul_of_nonneg_right coeff log0]

private theorem eventually_log_four_small :
    ∀ᶠ t : ℝ in atTop, Real.log t^4 ≤ t/230400 := by
  have small := (Real.isLittleO_pow_log_id_atTop (n:=4)).bound
    (show (0:ℝ) < 1/230400 by norm_num)
  filter_upwards [small,eventually_ge_atTop (0:ℝ)] with t h ht
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ Real.log t^4), id_eq,
    Real.norm_of_nonneg ht] at h
  linarith only [h]

private theorem footprintCost_mono {r s : ℕ} (hrs : r ≤ s) :
    LogCubedHullRates.footprintCost r ≤ LogCubedHullRates.footprintCost s := by
  have h : 4*(r:ℝ)+1 ≤ 4*(s:ℝ)+1 := by gcongr
  have nr : 0 ≤ Real.log (4*(r:ℝ)+1) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) r])
  have ns : 0 ≤ Real.log (4*(s:ℝ)+1) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) s])
  have log_le := Real.log_le_log (show 0 < 4*(r:ℝ)+1 by positivity) h
  unfold LogCubedHullRates.footprintCost
  nlinarith only [mul_nonneg (sub_nonneg.mpr log_le) (add_nonneg nr ns)]

/-- The terminal footprint, generation count, and response overhead fit
their budgets simultaneously up to the coupling-dependent depth. -/
theorem eventually_cheap_hull_room : ∀ᶠ t : ℝ in atTop, ∀ k ≤ cheapDepth t,
    LogCubedHullRates.footprintCost (4*spatialSize t k) ≤ t/64 ∧
    4*((k+1:ℕ):ℝ) ≤ t/16 ∧
    4+16*(2*(spatialSize t k:ℝ)+1) ≤ Real.exp (exponent k t/16) := by
  filter_upwards [eventually_ge_atTop (2000000:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ),
    eventually_depth_room,eventually_log_four_small] with t ht hlog room small
  intro k hk
  have log0 : 0 ≤ Real.log t := by linarith only [hlog]
  have logSq : Real.log t^2 ≤ Real.log t^4 := by
    nlinarith only [mul_nonneg (sq_nonneg (Real.log t))
      (show 0 ≤ Real.log t^2-1 by nlinarith only [sq_nonneg (Real.log t-1),hlog])]
  have log_le : Real.log t ≤ Real.log t^2 := by
    nlinarith only [mul_nonneg log0 (sub_nonneg.mpr hlog)]
  have count : (k:ℝ) ≤ Real.log t :=
    (Nat.cast_le.mpr hk).trans (cheapDepth_le_log (by linarith only [ht]))
  have size : (1:ℝ) ≤ spatialSize t k := by
    have h := two_le_spatialSize t k
    exact_mod_cast (show 1 ≤ spatialSize t k by omega)
  let B := 4*((4*spatialSize t k:ℕ):ℝ)+1
  have B1 : 1 ≤ B := by
    dsimp [B]
    linarith only [Nat.cast_nonneg (α:=ℝ) (4*spatialSize t k)]
  have BC : B ≤ 52*(spatialSize t k:ℝ) := by
    dsimp only [B]
    push_cast
    linarith only [size]
  have hB := cheap_log_spatial_bound ht hlog hk (zero_lt_one.trans_le B1) BC
  have square : Real.log B^2 ≤ 25*Real.log t^4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hB)
      (add_nonneg (show 0 ≤ 5*Real.log t^2 by positivity) (Real.log_nonneg B1))]
  refine ⟨?_,?_,?_⟩
  · change 72*(1+Real.log B^2) ≤ _
    linarith only [square,small,ht]
  · push_cast
    linarith only [count,log_le,logSq,small,ht]
  · let C := 4+16*(2*(spatialSize t k:ℝ)+1)
    have Cp : 0 < C := by dsimp [C]; positivity
    have CC : C ≤ 52*(spatialSize t k:ℝ) := by dsimp [C]; linarith only [size]
    have cLog := cheap_log_spatial_bound ht hlog hk Cp CC
    change C ≤ _
    rw [← Real.exp_log Cp]
    apply Real.exp_le_exp.mpr
    linarith only [cLog,logSq,small,ht,(room k hk).1]

theorem eventually_cheap_response_overhead : ∀ᶠ t : ℝ in atTop, ∀ k ≤ cheapDepth t,
    4+16*(2*(spatialSize t k:ℝ)+1) ≤ Real.exp (exponent k t/16) := by
  filter_upwards [eventually_cheap_hull_room] with t ht
  exact fun k hk => (ht k hk).2.2

/-- The fixed-floor mark price at an epoch whose mass exponent is at least
the logarithm of the coupling. -/
theorem cheap_fresh_price (P : DisorderLaw) {t A : ℝ} (ht : 64 ≤ t) (depth : t ≤ A)
    (density : 32*(P.densityBound:ℝ) ≤ t) {d : ℕ} (hd : (d:ℝ) ≤ A/64) :
    (4:ℝ≥0∞)^(width A+2*d)*((2*(P.densityBound:ℝ≥0∞))*ENNReal.ofReal (gapFloor A)) ≤
      ENNReal.ofReal (Real.exp (-t/16)) := by
  have rho : 2*(P.densityBound:ℝ) ≤ Real.exp (A/16) := by
    linarith only [Real.add_one_le_exp (A/16),depth,density]
  exact LogCubedEpochRates.fixed_floor_mark_price P (ht.trans depth) (by linarith only [ht,depth]) hd rho

theorem eventually_cheap_fresh_price (P : DisorderLaw) : ∀ᶠ t : ℝ in atTop, ∀ k ≤ cheapDepth t,
    ∀ d : ℕ, (d:ℝ) ≤ exponent k t/64 →
      (4:ℝ≥0∞)^(width (exponent k t)+2*d)*
        ((2*(P.densityBound:ℝ≥0∞))*ENNReal.ofReal (gapFloor (exponent k t))) ≤
        ENNReal.ofReal (Real.exp (-t/16)) := by
  filter_upwards [eventually_depth_room,eventually_ge_atTop (64:ℝ),
    eventually_ge_atTop (32*(P.densityBound:ℝ))] with t room ht density
  exact fun k hk _ hd => cheap_fresh_price P ht (room k hk).1 density hd

/-- The anchored hull tail holds throughout the cheap depth with one cold
threshold and one pair of tail constants. -/
theorem eventually_cheap_terminal_law (P : DisorderLaw) : ∀ᶠ t : ℝ in atTop,
    ∀ k ≤ cheapDepth t, ∀ (o : ℤ) (L : ℕ) (H : History P o L), Spatial t k H →
    ∀ r d : ℕ, r ≤ spatialSize t k → d ≤ spatialSize t k →
    ∀ (i : Fin L) (m : ℕ),
      law P {ω | ∃ I ∈ FiniteOrderSettlement.paid r d (H.certificate.mask ω), NearHull i I ∧ m ≤ I.card} ≤
        ENNReal.ofReal ((10*Real.exp (9/2))*Real.exp (-(1/6)*(1+Real.log (1+(m:ℝ))^2))) := by
  filter_upwards [eventually_cheap_hull_room] with t room
  intro k hk o L H data r d rr dd i m
  let D := r+max d 2
  have cap : D ≤ 2*spatialSize t k := by
    have hd := max_le dd (two_le_spatialSize t k)
    dsimp [D]
    omega
  have size : spatialSize t k+(D+spatialSize t k) ≤ 4*spatialSize t k := by omega
  have price : -(1/16:ℝ)*t = -t/16 := by ring
  have next := data.grow D
  rw [← price] at next
  have bill : 4*((k+1:ℕ):ℝ) ≤ (1/16:ℝ)*t := (room k hk).2.1.trans_eq (by ring)
  have cold : LogCubedHullRates.footprintCost (spatialSize t k+(D+spatialSize t k)) ≤ (1/16:ℝ)*t/4 :=
    ((footprintCost_mono size).trans (room k hk).1).trans_eq (by ring)
  simpa only [LocalMarks.paid,History.mask_grow,FiniteOrderSettlement.paid,D] using
    next.law_paid bill cold i m

end ImbrieModel.Multiscale.LogPower
