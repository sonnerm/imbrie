import imbrie.LogPowerHullEpoch

/-! # A deterministic spatial envelope for a fixed number of epochs -/

noncomputable section
open Filter MBL MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical ENNReal

namespace ImbrieModel.Multiscale.LogPowerHull
open FiniteOrder
open LogCubedEpochRates (width exponent coefficients coefficients_pos)
variable {P : DisorderLaw} {o : ℤ} {L : ℕ}

/-- Bound the raw witness radii, accumulated pads, and incoming physical
geometry by one deterministic radius at each epoch. -/
def spatialSize (t : ℝ) : ℕ → ℕ
  | 0 => 4*(LogSquaredSchedule.width ⌊t/2000000⌋₊+2)
  | k+1 => 16*(spatialSize t k+width (exponent k t))

/-- The outgoing occupied reserve may be enlarged to this padding so that
its complement is also a valid region for field response. -/
def responsePadding (t : ℝ) (k : ℕ) : ℕ := 4*(spatialSize t k+width (exponent k t))

def spatialCoeff : ℕ → ℝ
  | 0 => 16
  | k+1 => 16*(spatialCoeff k+1)

private theorem spatialCoeff_nonneg (k : ℕ) : 0 ≤ spatialCoeff k := by
  induction k with
  | zero => norm_num [spatialCoeff]
  | succ k ih => unfold spatialCoeff; positivity

private theorem coefficients_le_one (k : ℕ) :
    (coefficients k).1 ≤ 1 ∧ (coefficients k).2 ≤ 1 := by
  induction k with
  | zero => norm_num [coefficients]
  | succ k ih =>
    obtain ⟨c,v⟩ := ih
    obtain ⟨c0,_⟩ := coefficients_pos k
    rw [coefficients]
    dsimp only
    have h := mul_le_mul v c (by positivity : 0 ≤ (coefficients k).1) (by norm_num : (0:ℝ) ≤ 1)
    constructor <;> linarith only [h,v]

theorem two_le_spatialSize (t : ℝ) (k : ℕ) : 2 ≤ spatialSize t k := by
  induction k with
  | zero => unfold spatialSize; omega
  | succ k ih => unfold spatialSize; omega

/-- The coordinate radius of a completed fixed-depth history is polynomial
in the logarithm of the coupling, with the power appropriate to that epoch. -/
theorem spatialSize_le_polynomial {t : ℝ} (ht : 2000000 ≤ t) (k : ℕ) :
    (spatialSize t k:ℝ) ≤ spatialCoeff k*t^(k+1) := by
  have t1 : 1 ≤ t := by linarith only [ht]
  have tp (k : ℕ) : 0 ≤ t^k := pow_nonneg (zero_le_one.trans t1) _
  induction k with
  | zero =>
    have ww : (LogSquaredSchedule.width ⌊t/2000000⌋₊:ℝ) ≤ t/1000000 := by
      refine le_trans ?_ (LogCubedEpochRates.first_collar ht).1
      exact_mod_cast (le_max_right 2 (LogSquaredSchedule.width ⌊t/2000000⌋₊))
    simp only [spatialSize,spatialCoeff,zero_add,pow_one]
    push_cast
    linarith only [ht,ww]
  | succ k ih =>
    have wc : (width (exponent k t):ℝ) ≤ t^(k+2) := by
      have ec : 0 ≤ exponent k t/32 := by
        have e : 0 ≤ exponent k t := mul_nonneg (coefficients_pos k).1.le (tp (k+2))
        positivity
      refine (Nat.floor_le ec).trans ?_
      have h := mul_le_mul_of_nonneg_right (coefficients_le_one k).1 (tp (k+2))
      unfold exponent
      linarith only [h,tp (k+2)]
    have powStep : t^(k+1) ≤ t^(k+2) := by
      rw [show k+2 = (k+1)+1 by omega,pow_succ]
      exact (mul_le_mul_of_nonneg_left t1 (tp _)).trans_eq' (by ring)
    have old := ih.trans (mul_le_mul_of_nonneg_left powStep (spatialCoeff_nonneg k))
    simp only [spatialSize,spatialCoeff,show k+1+1=k+2 by omega]
    push_cast
    linarith only [old,wc]

/-- The common raw price holds throughout the epoch history; only the
per-generation accumulated buffers grow. -/
abbrev Spatial (t : ℝ) (k : ℕ) (H : History P o L) : Prop :=
  H.Bounds (spatialSize t k) (spatialSize t k) (k+1) (ENNReal.ofReal (Real.exp (-t/16)))

theorem spatial_seed (t : ℝ) (raw : LocalMarks P o L) (radius : raw.radius ≤ spatialSize t 0)
    (cost : raw.cost ≤ ENNReal.ofReal (Real.exp (-t/16))) : Spatial t 0 (History.seed raw) := by
  have h := History.seed_bounds raw
  exact ⟨fun g hg => (h.radius g hg).trans radius,
    fun g hg => (h.padding g hg).trans (Nat.zero_le _),h.count,fun g hg => (h.prices g hg).trans cost⟩


/-- The initial history has precisely the physically attained bare marks. -/
theorem eventually_seed (P : DisorderLaw) : ∀ᶠ t : ℝ in atTop, ∀ (o : ℤ) (L : ℕ),
    let w := LogSquaredSchedule.width ⌊t/2000000⌋₊
    ∃ H : History P o L, Spatial t 0 H ∧ H.certificate.mask = FiniteOrderHull.marks w t o L := by
  filter_upwards [eventually_ge_atTop (2000000:ℝ),LogSquaredSchedule.eventually_marks_density P
    (κ := 1) (by norm_num)] with t ht priced
  intro o L w
  have n : 1 ≤ ⌊t/2000000⌋₊ := Nat.le_floor (by push_cast; linarith only [ht])
  let A := LocalMarks.bare P o L w t (ENNReal.ofReal (Real.exp (-t/16)))
    (priced _ n (by rw [LogSquaredSchedule.last_one]) o L)
  refine ⟨History.seed A,spatial_seed t A ?_ le_rfl,?_⟩
  · change w+2 ≤ 4*(w+2)
    omega
  · funext ω
    exact History.mask_seed A ω

/-- The new response halo pays each possible coordinate whose change can
move a failed short-support test, and envelops the inherited anchor reads. -/
theorem response_padding (t : ℝ) (k : ℕ) (H : History P o L) (h : Spatial t k H)
    {oldPad R : ℕ} (old : oldPad ≤ spatialSize t k) (reads : R ≤ spatialSize t k) :
    oldPad ≤ responsePadding t k ∧ width (exponent k t)+R ≤ responsePadding t k ∧
    H.certificate.radius ≤ responsePadding t k ∧ responsePadding t k ≤ spatialSize t (k+1) := by
  have j := H.radius_le _ _ h.radius h.padding
  rw [show spatialSize t (k+1) = 16*(spatialSize t k+width (exponent k t)) from rfl]
  unfold responsePadding
  omega

/-- The exact mixed-generation next history fits the deterministic spatial
bound. This permits one generic record to be carried through every epoch. -/
theorem spatial_advance (t : ℝ) (k : ℕ) (H : History P o L) (h : Spatial t k H)
    (oldPad : ℕ) (ref : InstalledReference o L) (R : ℕ)
    (old : oldPad ≤ spatialSize t k) (collar : ref.collar ≤ spatialSize t k) (read : R ≤ spatialSize t k)
    (reads : GapReads ref R) (slope : ref.slope ≤ 1)
    (meas : ∀ i, MeasurableSet {ω | Clear (ref.paid ω) i})
    (off : ∀ᵐ ω ∂law P, ∀ i, i ∉ (H.certificate.pad oldPad).mask ω → Clear (ref.paid ω) i)
    (price : (4:ℝ≥0∞)^(width (exponent k t)+2*ref.collar)*
      ((2*(P.densityBound:ℝ≥0∞))*ENNReal.ofReal (LogCubedEpochRates.gapFloor (exponent k t))) ≤
      ENNReal.ofReal (Real.exp (-t/16))) :
    Spatial t (k+1) (nextHistory H oldPad ref (width (exponent k t)) R
      (LogCubedEpochRates.gapFloor (exponent k t)) reads slope meas off) := by
  let W := width (exponent k t)
  let G := freshMarks ref (H.certificate.pad oldPad) W R (LogCubedEpochRates.gapFloor (exponent k t))
    reads slope meas off
  let added := oldPad+ref.collar+W
  have raw := h.next added G price
  have cert := H.radius_le _ _ h.radius h.padding
  have fresh : G.radius ≤ W+3*spatialSize t k := by
    change W+max R (H.certificate.radius+oldPad) ≤ _
    apply Nat.add_le_add_left
    exact max_le (by omega) (by omega)
  have radius : max (spatialSize t k) G.radius ≤ spatialSize t (k+1) := by
    rw [spatialSize]
    exact max_le (by dsimp [W] at fresh; omega) (by dsimp [W] at fresh; omega)
  have enlarge : added+spatialSize t k ≤ spatialSize t (k+1) := by
    rw [spatialSize]
    dsimp [added,W]
    omega
  exact ⟨fun g hg => (raw.radius g hg).trans radius,fun g hg => (raw.padding g hg).trans enlarge,
    raw.count,raw.prices⟩

/-- The physical terminal hulls use the one spatial invariant. The constants
in the law are independent of `k` even though the cold threshold changes. -/
theorem eventually_terminal_law (P : DisorderLaw) (k : ℕ) : ∀ᶠ t : ℝ in atTop,
    ∀ (o : ℤ) (L : ℕ) (H : History P o L), Spatial t k H →
    ∀ r d : ℕ, r ≤ spatialSize t k → d ≤ spatialSize t k →
    ∀ (i : Fin L) (m : ℕ),
      law P {ω | ∃ I ∈ FiniteOrderSettlement.paid r d (H.certificate.mask ω), NearHull i I ∧ m ≤ I.card} ≤
        ENNReal.ofReal ((10*Real.exp (9/2))*Real.exp (-(1/6)*(1+Real.log (1+(m:ℝ))^2))) := by
  filter_upwards [eventually_ge_atTop (2000000:ℝ), History.eventually_law_paid P
    (C := 4*spatialCoeff k) (ρ := 1/16) (mul_nonneg (by norm_num) (spatialCoeff_nonneg k))
    (by norm_num) (k+1) (k+1)] with t ht hull
  intro o L H data r d rr dd i m
  let D := r+max d 2
  have p : -(1/16:ℝ)*t = -t/16 := by ring
  have next := data.grow D
  rw [← p] at next
  have cap : D ≤ 2*spatialSize t k := by
    dsimp [D]
    have hd := max_le dd (two_le_spatialSize t k)
    omega
  have poly : ((spatialSize t k+(D+spatialSize t k):ℕ):ℝ) ≤ (4*spatialCoeff k)*t^(k+1) := by
    have h : spatialSize t k+(D+spatialSize t k) ≤ 4*spatialSize t k := by omega
    have cast : ((spatialSize t k+(D+spatialSize t k):ℕ):ℝ) ≤ 4*(spatialSize t k:ℝ) := by exact_mod_cast h
    exact cast.trans ((mul_le_mul_of_nonneg_left (spatialSize_le_polynomial ht k) (by norm_num)).trans_eq (by ring))
  simpa only [LocalMarks.paid,History.mask_grow,FiniteOrderSettlement.paid,D] using
    hull o L (H.grow D) (spatialSize t k) (D+spatialSize t k) next poly i m

end ImbrieModel.Multiscale.LogPowerHull
