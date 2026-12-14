import imbrie.FirstPaddedHull

/-! # Uniform hull constants and a finite-depth cutoff -/

noncomputable section
open MBL MeasureTheory Filter BoundedMBL BoundedMBL.Multiscale
open scoped ENNReal

namespace ImbrieModel.Multiscale.UniformHullCutoff

/-- For a fixed positive hull exponent, the lower bound on `t = -log |γ|`
includes a term proportional to the padded disorder radius. -/
def hullThreshold (P : DisorderLaw) (A : ℝ) (w d : ℕ) : ℝ :=
  max (FirstPaddedHull.threshold P w d) (12000*A*((4*((w+2)+d)+1:ℕ):ℝ))

def hullFactor (A : ℝ) : ℝ := 10*Real.exp (9/(12*A))

theorem hullFactor_pos (A : ℝ) : 0 < hullFactor A := by
  unfold hullFactor
  positivity

/-- Uniform hull constants for any mark set certified by the indicated
finite-coordinate events. The certification is an input at each level. -/
theorem law_padded (P : DisorderLaw) (t A : ℝ) (hA : 0 < A)
    (w d : ℕ) (cold : hullThreshold P A w d ≤ t) (o : ℤ) {L : ℕ}
    (M : Disorder → Region L)
    (cover : ∀ ω i, i ∈ M ω → FiniteScaleHull.chunk o i.val (w+2) ω ∈ FirstPaddedHull.test t w)
    (i : Fin L) (m : ℕ) :
    law P {ω | ∃ I ∈ contiguousComponents (pad d (M ω)), NearHull i I ∧ m ≤ I.card} ≤
      ENNReal.ofReal (hullFactor A * Real.exp (-A*(1+Real.log (1+(m:ℝ))^2))) := by
  let D := ((4*((w+2)+d)+1:ℕ):ℝ)
  let α := t/(2000*D)
  have pos : 0 < D := by dsimp only [D]; positivity
  have room : 12000*A*D ≤ t := (le_max_right ..).trans cold
  have ratio : 6*A ≤ α := by
    apply (le_div_iff₀ (by positivity : 0 < 2000*D)).mpr
    linarith only [room]
  have sharp := FirstPaddedHull.padded_law P t w d ((le_max_left ..).trans cold) o M cover i m
  simp only [TerminalTruncation.enlargedPaid_of_mask] at sharp
  apply sharp.trans
  apply ENNReal.ofReal_le_ofReal
  have factor : Real.exp (9/(2*α)) ≤ Real.exp (9/(12*A)) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [ratio])
  have tail : Real.exp (-(α/6)*(1+Real.log (1+(m:ℝ))^2)) ≤
      Real.exp (-A*(1+Real.log (1+(m:ℝ))^2)) := by
    apply Real.exp_le_exp.mpr
    have mul := mul_le_mul_of_nonneg_right (show A ≤ α/6 by linarith only [ratio])
      (by positivity : 0 ≤ 1+Real.log (1+(m:ℝ))^2)
    linarith only [mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left factor (by norm_num)) tail
    (by positivity) (hullFactor_pos A).le

/-- If the initial defect density is at most `exp(-ρ*t)`, this threshold
pays for observing a defect within one scale length at weight `κ`. -/
def diluteThreshold (ρ κ ℓ : ℝ) : ℝ :=
  (Real.log ℓ+κ*(Real.log ℓ)^2)/ρ

theorem dilute_bound {ρ κ ℓ t q : ℝ} (hρ : 0 < ρ) (hℓ : 0 < ℓ)
    (cold : diluteThreshold ρ κ ℓ ≤ t) (density : q ≤ Real.exp (-ρ*t)) :
    q*ℓ*Real.exp (κ*(Real.log ℓ)^2) ≤ 1 := by
  have log_bound : Real.log ℓ+κ*(Real.log ℓ)^2 ≤ ρ*t := by
    have le := (div_le_iff₀ hρ).mp cold
    simpa only [mul_comm t] using le
  calc
    _ ≤ Real.exp (-ρ*t)*ℓ*Real.exp (κ*(Real.log ℓ)^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right density hℓ.le) (Real.exp_pos _).le
    _ = Real.exp (-ρ*t+Real.log ℓ+κ*(Real.log ℓ)^2) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_log hℓ]
    _ ≤ _ := Real.exp_le_one_iff.mpr (by linarith only [log_bound])

theorem geometric_diluteThreshold (ρ κ : ℝ) (k : ℕ) :
    diluteThreshold ρ κ ((15/8:ℝ)^k) =
      ((k:ℝ)*Real.log (15/8)+κ*((k:ℝ)*Real.log (15/8))^2)/ρ := by
  simp only [diluteThreshold,Real.log_pow]

def levelThreshold (P : DisorderLaw) (A ρ κ : ℝ) (width padding : ℕ → ℕ) (length : ℕ → ℝ)
    (k : ℕ) : ℝ :=
  max (hullThreshold P A (width k) (padding k)) (diluteThreshold ρ κ (length k))

/-- Take a prefix maximum so that no monotonicity assumptions are needed on
the supplied finite-coordinate schedules. -/
def prefixThreshold (P : DisorderLaw) (A ρ κ : ℝ) (width padding : ℕ → ℕ) (length : ℕ → ℝ) :
    ℕ → ℝ
  | 0 => levelThreshold P A ρ κ width padding length 0
  | k+1 => max (prefixThreshold P A ρ κ width padding length k)
      (levelThreshold P A ρ κ width padding length (k+1))

theorem level_le_prefix (P : DisorderLaw) (A ρ κ : ℝ) (width padding : ℕ → ℕ) (length : ℕ → ℝ)
    {j k : ℕ} (le : j ≤ k) :
    levelThreshold P A ρ κ width padding length j ≤ prefixThreshold P A ρ κ width padding length k := by
  induction k with
  | zero =>
    have eq : j = 0 := by omega
    subst j
    rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · subst j
      exact le_max_right ..
    · exact (ih (Nat.le_of_lt_succ lt)).trans (le_max_left ..)

/-- Bound the finite run by degree summability and both prefix thresholds. -/
def last (P : DisorderLaw) (A ρ κ a b : ℝ) (width padding : ℕ → ℕ) (length : ℕ → ℝ)
    (t : ℝ) : ℕ :=
  Nat.findGreatest (fun k => prefixThreshold P A ρ κ width padding length k ≤ t)
    (FiniteScaleRates.lastScale a b t)

theorem last_le_rate (P : DisorderLaw) (A ρ κ a b : ℝ) (width padding : ℕ → ℕ)
    (length : ℕ → ℝ) (t : ℝ) :
    last P A ρ κ a b width padding length t ≤ FiniteScaleRates.lastScale a b t :=
  Nat.findGreatest_le _

theorem level_threshold_at_last {P : DisorderLaw} {A ρ κ a b t : ℝ} {width padding : ℕ → ℕ}
    {length : ℕ → ℝ} (start : prefixThreshold P A ρ κ width padding length 0 ≤ t)
    {k : ℕ} (hk : k ≤ last P A ρ κ a b width padding length t) :
    levelThreshold P A ρ κ width padding length k ≤ t :=
  (level_le_prefix P A ρ κ width padding length hk).trans
    (Nat.findGreatest_spec (P := fun j => prefixThreshold P A ρ κ width padding length j ≤ t)
      (Nat.zero_le (FiniteScaleRates.lastScale a b t)) start)

theorem tendsto_last (P : DisorderLaw) (A ρ κ : ℝ) (width padding : ℕ → ℕ) (length : ℕ → ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (last P A ρ κ a b width padding length) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [tendsto_atTop.mp (FiniteScaleRates.tendsto_lastScale ha hb) k,
    eventually_ge_atTop (prefixThreshold P A ρ κ width padding length k)] with t degree warm
  exact Nat.le_findGreatest degree warm

theorem at_level {P : DisorderLaw} {A ρ κ a b t : ℝ} {width padding : ℕ → ℕ}
    {length : ℕ → ℝ} (hb : 0 < b) (initialRate : 3*b < a*t)
    (start : prefixThreshold P A ρ κ width padding length 0 ≤ t)
    {k : ℕ} (hk : k ≤ last P A ρ κ a b width padding length t) :
    0 < FiniteScaleRates.rejectionRate a b t k ∧
      hullThreshold P A (width k) (padding k) ≤ t ∧ diluteThreshold ρ κ (length k) ≤ t := by
  have threshold := level_threshold_at_last start hk
  exact ⟨(FiniteScaleRates.admissible_iff_le_lastScale hb initialRate k).mpr
    (hk.trans (last_le_rate P A ρ κ a b width padding length t)),
    (le_max_left ..).trans threshold,(le_max_right ..).trans threshold⟩

end ImbrieModel.Multiscale.UniformHullCutoff
