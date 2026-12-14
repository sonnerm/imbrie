import imbrie.LargeVolumeHull

/-! # Uniform hull bounds at exponential spatial radii -/

noncomputable section
open Filter MBL MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical ENNReal

namespace ImbrieModel.Multiscale.LogPower
open FiniteOrder LogPowerHull
open LogCubedEpochRates (width gapFloor)

/-- A common upper bound on the radii and buffers allowed in a
terminal history. -/
def fullSpatialCap (t : ℝ) : ℝ := Real.exp (Real.sqrt t/512)

private theorem full_log_bound {t B : ℝ} (ht : 32768 ≤ Real.sqrt t)
    (positive : 0 < B) (size : B ≤ 52*fullSpatialCap t) :
    Real.log B ≤ Real.sqrt t/256 := by
  have big : (52:ℝ) ≤ fullSpatialCap t := by
    unfold fullSpatialCap
    linarith only [ht,Real.add_one_le_exp (Real.sqrt t/512)]
  have h : B ≤ Real.exp (Real.sqrt t/256) := calc
    _ ≤ 52*fullSpatialCap t := size
    _ ≤ fullSpatialCap t*fullSpatialCap t :=
      mul_le_mul_of_nonneg_right big (Real.exp_pos _).le
    _ = _ := by unfold fullSpatialCap; rw [← Real.exp_add]; congr 1; ring
  simpa only [Real.log_exp] using Real.log_le_log positive h

/-- Padding can reach four times the radius cap before pricing a hull. -/
theorem full_footprint_room {t : ℝ} (ht : 32768 ≤ Real.sqrt t) {r : ℕ}
    (size : (r:ℝ) ≤ 4*fullSpatialCap t) :
    LogCubedHullRates.footprintCost r ≤ t/64 := by
  have root0 := Real.sqrt_nonneg t
  have t0 := (Real.sqrt_pos.mp (show 0 < Real.sqrt t by linarith only [ht])).le
  have rootSq := Real.sq_sqrt t0
  have big : 1 ≤ fullSpatialCap t := Real.one_le_exp_iff.mpr (by positivity)
  have cap : 4*(r:ℝ)+1 ≤ 52*fullSpatialCap t := by linarith only [size,big]
  have h := full_log_bound ht (show 0 < 4*(r:ℝ)+1 by positivity) cap
  have log0 : 0 ≤ Real.log (4*(r:ℝ)+1) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) r])
  have square := pow_le_pow_left₀ log0 h 2
  have cold := mul_le_mul_of_nonneg_right ht root0
  unfold LogCubedHullRates.footprintCost
  nlinarith only [square,cold,rootSq,ht]

/-- All histories with at most sqrt t raw generations share one
generation-count budget. -/
theorem full_count_room {t : ℝ} (ht : 32768 ≤ Real.sqrt t) {N : ℕ}
    (count : (N:ℝ) ≤ Real.sqrt t) : 4*(N:ℝ) ≤ t/16 := by
  have t0 := (Real.sqrt_pos.mp (show 0 < Real.sqrt t by linarith only [ht])).le
  have h := mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg t)
  nlinarith only [count,Real.sq_sqrt t0,h]

/-- The same radius cap pays the number of local response terms whenever
the epoch mass exponent is at least t. -/
theorem full_response_overhead {t A : ℝ} (ht : 32768 ≤ Real.sqrt t) (depth : t ≤ A)
    {r : ℕ} (size : (r:ℝ) ≤ fullSpatialCap t) :
    4+16*(2*(r:ℝ)+1) ≤ Real.exp (A/16) := by
  have t0 := (Real.sqrt_pos.mp (show 0 < Real.sqrt t by linarith only [ht])).le
  have big : 1 ≤ fullSpatialCap t := Real.one_le_exp_iff.mpr (by positivity)
  let B := 4+16*(2*(r:ℝ)+1)
  have B0 : 0 < B := by dsimp [B]; positivity
  have cap : B ≤ 52*fullSpatialCap t := by dsimp [B]; linarith only [big,size]
  have h := full_log_bound ht B0 cap
  have cold := mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg t)
  change B ≤ _
  rw [← Real.exp_log B0,Real.exp_le_exp]
  nlinarith only [depth,h,Real.sq_sqrt t0,cold]

/-- Fresh witnesses have the common raw mark price uniformly in the epoch,
even for superpolynomial mass exponents. -/
theorem eventually_full_fresh_price (P : DisorderLaw) : ∀ᶠ t : ℝ in atTop, ∀ A ≥ t,
    ∀ d : ℕ, (d:ℝ) ≤ A/64 →
      (4:ℝ≥0∞)^(width A+2*d)*((2*(P.densityBound:ℝ≥0∞))*ENNReal.ofReal (gapFloor A)) ≤
        ENNReal.ofReal (Real.exp (-t/16)) := by
  filter_upwards [eventually_ge_atTop (64:ℝ),eventually_ge_atTop (32*(P.densityBound:ℝ))] with
    t ht density
  exact fun _ depth _ hd => cheap_fresh_price P ht depth density hd

/-- A mixed-generation history with exponentially large radius and no
more than sqrt t generations has the common anchored terminal hull tail. -/
theorem full_terminal_law {P : DisorderLaw} {o : ℤ} {L : ℕ} {t : ℝ}
    (ht : 32768 ≤ Real.sqrt t) (H : History P o L) {S N : ℕ}
    (size : (S:ℝ) ≤ fullSpatialCap t) (count : (N:ℝ) ≤ Real.sqrt t)
    (data : H.Bounds S S N (ENNReal.ofReal (Real.exp (-t/16))))
    {r d : ℕ} (rr : r ≤ S) (dd : d ≤ S) (two : 2 ≤ S) (i : Fin L) (m : ℕ) :
    law P {ω | ∃ I ∈ FiniteOrderSettlement.paid r d (H.certificate.mask ω), NearHull i I ∧ m ≤ I.card} ≤
      ENNReal.ofReal ((10*Real.exp (9/2))*Real.exp (-(1/6)*(1+Real.log (1+(m:ℝ))^2))) := by
  let D := r+max d 2
  have maxd := max_le dd two
  have padded : S+(D+S) ≤ 4*S := by dsimp only [D]; omega
  have paddedReal : ((S+(D+S):ℕ):ℝ) ≤ 4*(S:ℝ) := by exact_mod_cast padded
  have foot := full_footprint_room ht
    (paddedReal.trans (mul_le_mul_of_nonneg_left size (by norm_num)))
  have room := (full_count_room ht count).trans_eq (show t/16=(1/16:ℝ)*t by ring)
  have cold := foot.trans_eq (show t/64=(1/16:ℝ)*t/4 by ring)
  have price : -(1/16:ℝ)*t = -t/16 := by ring
  have next := data.grow D
  rw [← price] at next
  simpa only [LocalMarks.paid,History.mask_grow,FiniteOrderSettlement.paid,D] using
    next.law_paid room cold i m

theorem eventually_full_terminal_law (P : DisorderLaw) : ∀ᶠ t : ℝ in atTop,
    ∀ (o : ℤ) (L : ℕ) (H : History P o L) (S N : ℕ),
    (S:ℝ) ≤ fullSpatialCap t → (N:ℝ) ≤ Real.sqrt t →
    H.Bounds S S N (ENNReal.ofReal (Real.exp (-t/16))) →
    ∀ r d : ℕ, r ≤ S → d ≤ S → 2 ≤ S → ∀ (i : Fin L) (m : ℕ),
      law P {ω | ∃ I ∈ FiniteOrderSettlement.paid r d (H.certificate.mask ω), NearHull i I ∧ m ≤ I.card} ≤
        ENNReal.ofReal ((10*Real.exp (9/2))*Real.exp (-(1/6)*(1+Real.log (1+(m:ℝ))^2))) := by
  filter_upwards [Real.tendsto_sqrt_atTop.eventually_ge_atTop (32768:ℝ)] with t ht
  exact fun _ _ H _ _ size count data _ _ rr dd two i m =>
    full_terminal_law ht H size count data rr dd two i m

end ImbrieModel.Multiscale.LogPower
