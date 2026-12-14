import imbrie.LogPowerHullHistory
import imbrie.FrozenEpochTrial

/-! # A mixed-generation local hull update for one frozen epoch -/

noncomputable section
open Filter MBL MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical ENNReal

namespace ImbrieModel.Multiscale.LogPowerHull
open FiniteScaleHull FiniteOrder FrozenEpoch
open LogCubedEpochRates (coefficients_pos coefficients eventually_epoch_room exponent fixed_floor_mark_price)
variable {P : DisorderLaw} {o : ℤ} {L : ℕ}

/-- The installed energy gap reads no disorder outside the fixed radius
around the sites changed by the transition. -/
def GapReads (ref : InstalledReference o L) (R : ℕ) : Prop :=
  ∀ {S : Region L} {ω ω' : Disorder}, LogCubedEpochFootprint.Agree o R S ω ω' →
    ∀ s u : Config L, (∀ j ∉ S, s j = u j) →
      ref.energy ω s-ref.energy ω u = ref.energy ω' s-ref.energy ω' u

private theorem fresh_reads (ref : InstalledReference o L) (old : LocalMarks P o L) (W R : ℕ) (g : ℝ)
    (reads : GapReads ref R) (i : Fin L) (ω ω' : Disorder)
    (eq : chunk o i.val (W+max R old.radius) ω = chunk o i.val (W+max R old.radius) ω') :
    i ∈ newMarks ref old.mask W g ω ↔ i ∈ newMarks ref old.mask W g ω' := by
  have Rle : R ≤ max R old.radius := le_max_left ..
  have Ole : old.radius ≤ max R old.radius := le_max_right ..
  let F := anchor L W i.val
  have read : LogCubedEpochFootprint.Agree o R F ω ω' := by
    intro j hj z lo hi
    change j ∈ anchor L W i.val at hj
    simp only [anchor,Finset.mem_filter,Finset.mem_univ,true_and] at hj
    exact FrozenEpoch.chunk_eq_coord eq (by omega) (by omega)
  have mask (j : Fin L) (hj : j ∈ F) : j ∈ old.mask ω ↔ j ∈ old.mask ω' := by
    change j ∈ anchor L W i.val at hj
    simp only [anchor,Finset.mem_filter,Finset.mem_univ,true_and] at hj
    exact old.reads j ω ω' (chunk_eq_of_near eq (d := W) (by omega) (by omega) (by omega))
  have exactMark (v : Disorder) : i ∈ newMarks ref old.mask W g v ↔ v ∈ clearGapEvent ref.energy old.mask F g := by
    simp only [newMarks,Finset.mem_filter,Finset.mem_univ,true_and,F]
  rw [exactMark ω,exactMark ω']
  unfold clearGapEvent
  simp only [Set.mem_ofPred_eq]
  apply exists_congr
  intro s
  apply exists_congr
  intro u
  by_cases same : ∀ j ∉ F, s j = u j
  · rw [reads read s u same]
    have free : (∀ j, s j ≠ u j → j ∉ old.mask ω) ↔
        (∀ j, s j ≠ u j → j ∉ old.mask ω') := by
      have mem (j : Fin L) (test : s j ≠ u j) : j ∈ F :=
        Classical.byContradiction (fun out => test (same j out))
      exact ⟨fun h j hit => (mask j (mem j hit)).not.mp (h j hit),
        fun h j hit => (mask j (mem j hit)).not.mpr (h j hit)⟩
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr free Iff.rfl
  · simp [same]

/-- A new frozen epoch introduces fresh, unpadded small-gap witnesses.
Old mask data are read only to verify that each changed site is clear. -/
def freshMarks (ref : InstalledReference o L) (old : LocalMarks P o L) (W R : ℕ) (g : ℝ)
    (reads : GapReads ref R) (slope : ref.slope ≤ 1)
    (measClear : ∀ i, MeasurableSet {ω | Clear (ref.paid ω) i})
    (offOld : ∀ᵐ ω ∂law P, ∀ i, i ∉ old.mask ω → Clear (ref.paid ω) i) : LocalMarks P o L where
  mask := newMarks ref old.mask W g
  radius := W+max R old.radius
  cost := (4:ℝ≥0∞)^(W+2*ref.collar) * ((2*(P.densityBound:ℝ≥0∞))*ENNReal.ofReal g)
  measurable_mem := by
    intro i
    simp only [newMarks,Finset.mem_filter,Finset.mem_univ,true_and]
    exact measurable_clearGapEvent ref.energy old.mask (anchor L W i.val) g ref.measurable_energy old.measurable_mem
  reads := fresh_reads ref old W R g reads
  price := by
    intro i
    simp only [newMarks,Finset.mem_filter,Finset.mem_univ,true_and]
    have count : (pad ref.collar (anchor L W i.val)).card ≤ W+2*ref.collar :=
      (pad_card (anchor_interval W i.val) ref.collar).trans (Nat.add_le_add_right (anchor_card_le W i.val) _)
    exact (law_clearGapEvent P ref slope measClear old.mask offOld (anchor L W i.val) g).trans
      (mul_le_mul_left (pow_le_pow_right₀ (by norm_num : (1:ℝ≥0∞) ≤ 4) count) _)

/-- Equality of the old reserve hull family suffices for the clear-pivot
premise used to price fresh witnesses. -/
theorem off_old_of_paid_ae (ref : InstalledReference o L) (old : LocalMarks P o L)
    (paid : ref.paid =ᵐ[law P] old.paid) :
    ∀ᵐ ω ∂law P, ∀ i, i ∉ old.mask ω → Clear (ref.paid ω) i := by
  filter_upwards [paid] with ω eq i outside
  rw [eq]
  exact (old.clear_iff i ω).mpr outside

/-- Keep earlier certificates as distinct generations, increasing each
buffer once, and add the epoch's fresh small-gap witness. -/
def nextHistory (H : History P o L) (oldPad : ℕ) (ref : InstalledReference o L) (W R : ℕ) (g : ℝ)
    (reads : GapReads ref R) (slope : ref.slope ≤ 1)
    (measClear : ∀ i, MeasurableSet {ω | Clear (ref.paid ω) i})
    (offOld : ∀ᵐ ω ∂law P, ∀ i, i ∉ (H.certificate.pad oldPad).mask ω → Clear (ref.paid ω) i) :
    History P o L :=
  H.next (oldPad+ref.collar+W) (freshMarks ref (H.certificate.pad oldPad) W R g reads slope measClear offOld)

/-- The output anchor mask covers every failed short interval used by the
actual frozen run, including windows touching any older reserve. -/
theorem nextHistory_covers (H : History P o L) (oldPad : ℕ) (ref : InstalledReference o L) (W R : ℕ) (g : ℝ)
    (reads : GapReads ref R) (slope : ref.slope ≤ 1)
    (measClear : ∀ i, MeasurableSet {ω | Clear (ref.paid ω) i})
    (offOld : ∀ᵐ ω ∂law P, ∀ i, i ∉ (H.certificate.pad oldPad).mask ω → Clear (ref.paid ω) i)
    (ω : Disorder) (F : Region L) (short : F.card ≤ W)
    (int : ∀ a ∈ F, ∀ b ∈ F, Finset.Icc a b ⊆ F)
    (failed : ¬Pass (ref.energy ω) g ref.collar ((H.certificate.pad oldPad).mask ω) F) :
    ∃ i ∈ (nextHistory H oldPad ref W R g reads slope measClear offOld).certificate.mask ω, F ⊆ ball i W := by
  unfold nextHistory
  rw [History.mask_next]
  exact covers_mask ref H.certificate.mask oldPad W g ω F short int failed


/-- At every fixed epoch index, the fixed-floor test pays the same raw
mark density as the original bare tests. -/
theorem eventually_fresh_price (P : DisorderLaw) (k : ℕ) : ∀ᶠ t : ℝ in Filter.atTop,
    let A := LogCubedEpochRates.exponent k t
    ∀ d : ℕ, (d:ℝ) ≤ A/64 →
      (4:ℝ≥0∞)^(LogCubedEpochRates.width A+2*d)*
        ((2*(P.densityBound:ℝ≥0∞))*ENNReal.ofReal (LogCubedEpochRates.gapFloor A)) ≤
        ENNReal.ofReal (Real.exp (-t/16)) := by
  have a := (coefficients_pos k).1
  filter_upwards [eventually_epoch_room k,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (1/(coefficients k).1),eventually_ge_atTop (32*(P.densityBound:ℝ))] with
    t room ht expRoom density
  intro A d hd
  have ct : 1 ≤ (coefficients k).1*t := by
    simpa only [mul_comm] using (div_le_iff₀ a).mp expRoom
  have power : t ≤ t^(k+1) := by
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ ht : 1 ≤ t^k) (zero_le_one.trans ht)
  have big : t ≤ A := by
    change t ≤ exponent k t
    unfold exponent
    rw [show k+2=k+1+1 by omega,pow_succ]
    exact power.trans (show t^(k+1) ≤ (coefficients k).1*(t^(k+1)*t) from by
      simpa only [one_mul,mul_one,mul_comm,mul_left_comm,mul_assoc] using
        mul_le_mul_of_nonneg_right ct (show 0 ≤ t^(k+1) by positivity))
  have aSize : 64 ≤ A := by linarith only [room.1]
  have rho : 2*(P.densityBound:ℝ) ≤ Real.exp (A/16) := by
    linarith only [Real.add_one_le_exp (A/16),big,density]
  exact fixed_floor_mark_price P aSize (by linarith only [big,ht]) hd rho

end ImbrieModel.Multiscale.LogPowerHull
