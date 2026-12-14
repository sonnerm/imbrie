import imbrie.ext.heavy_tail.Model
import imbrie.ext.weak_link.EnsembleCuts

/-!
# Scales of the heavy-tailed chain

Facts about the pinning scales `Q`, the gap scale `gap`, and the single-site functions
`pin`, `ca`, `cb` at sites that are frozen at a given scale.
-/

open MBL MeasureTheory

noncomputable section

namespace HeavyTail

open WeakLink (ensembleCutLevel)

/-! ### The scales -/

/-- The inverse gap scale at width `n`. -/
def gapK (n : ℕ) : ℕ := 4096 ^ n * 96 * n * Qb (n - 1)

/-- The level spacing required of an interval of `n` sites. -/
def gap (n : ℕ) : ℝ := ((gapK n : ℝ)⁻¹) ^ 4 ^ n

theorem Q_pos (n : ℕ) : 0 < Q n := by
  unfold Q
  positivity

theorem Qb_pos (n : ℕ) : 0 < Qb n := pow_pos (Q_pos n) 2

theorem Q_le_Qb (n : ℕ) : Q n ≤ Qb n := Nat.le_self_pow two_ne_zero _

/-- The scales grow fast enough for the recursion: the next scale pays for the prefactor of
the off-resonant rotation and for a power `4^(n+1)` of the inverse gap scale. -/
theorem Q_rec_large (n : ℕ) :
    10240 * (n + 1) ^ 4 * 8 ^ (n + 1) * (4096 ^ (n + 1) * 96 * (n + 1) * Q n ^ 2) ^ 4 ^ (n + 1) ≤
      Q (n + 1) := by
  obtain ⟨E, hE⟩ : ∃ E, E = 2 ^ (n ^ 2 + 3 * n + 5) := ⟨_, rfl⟩
  have ih : Q n = 2 ^ E := by rw [hE]; rfl
  have hn1 : n + 1 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self.le
  have hE1 : 13 * n + 21 ≤ E := by
    have h1 : 2 ^ (n + 5) ≤ E := by
      rw [hE]
      exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have h2 : 2 ^ (n + 5) = 32 * 2 ^ n := by rw [pow_add]; ring
    have h3 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    omega
  have hinner : 4096 ^ (n + 1) * 96 * (n + 1) * Q n ^ 2 ≤ 2 ^ (3 * E) := by
    calc 4096 ^ (n + 1) * 96 * (n + 1) * Q n ^ 2
        ≤ 2 ^ (12 * (n + 1)) * 2 ^ 7 * 2 ^ (n + 1) * (2 ^ E) ^ 2 := by
          have h4 : 4096 ^ (n + 1) = 2 ^ (12 * (n + 1)) := by
            rw [pow_mul]
            norm_num
          rw [h4, ih]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by norm_num)) hn1) le_rfl
      _ = 2 ^ (13 * n + 20 + 2 * E) := by
          rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
          congr 1
          ring
      _ ≤ 2 ^ (3 * E) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpre : 10240 * (n + 1) ^ 4 * 8 ^ (n + 1) ≤ 2 ^ (E * 4 ^ (n + 1)) := by
    calc 10240 * (n + 1) ^ 4 * 8 ^ (n + 1)
        ≤ 2 ^ 14 * (2 ^ (n + 1)) ^ 4 * 2 ^ (3 * (n + 1)) := by
          have h8 : 8 ^ (n + 1) = 2 ^ (3 * (n + 1)) := by
            rw [pow_mul]
            norm_num
          rw [h8]
          exact Nat.mul_le_mul (Nat.mul_le_mul (by norm_num)
            (Nat.pow_le_pow_left hn1 4)) le_rfl
      _ = 2 ^ (7 * n + 21) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
          congr 1
          ring
      _ ≤ 2 ^ (E * 4 ^ (n + 1)) := by
          apply Nat.pow_le_pow_right (by norm_num)
          have : 1 ≤ 4 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
          nlinarith
  have hexp : E * 4 ^ (n + 1) + 3 * E * 4 ^ (n + 1) = 2 ^ ((n + 1) ^ 2 + 3 * (n + 1) + 5) := by
    have h4 : (4 : ℕ) ^ (n + 1) = 2 ^ (2 * (n + 1)) := by
      rw [pow_mul]
      norm_num
    have h5 : 2 ^ ((n + 1) ^ 2 + 3 * (n + 1) + 5) = 4 * (E * 4 ^ (n + 1)) := by
      rw [hE, h4, ← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
      congr 1
      ring
    rw [h5]
    ring
  calc 10240 * (n + 1) ^ 4 * 8 ^ (n + 1) *
        (4096 ^ (n + 1) * 96 * (n + 1) * Q n ^ 2) ^ 4 ^ (n + 1)
      ≤ 2 ^ (E * 4 ^ (n + 1)) * (2 ^ (3 * E)) ^ 4 ^ (n + 1) :=
        Nat.mul_le_mul hpre (Nat.pow_le_pow_left hinner _)
    _ = 2 ^ (E * 4 ^ (n + 1) + 3 * E * 4 ^ (n + 1)) := by
        rw [← pow_mul, ← pow_add]
    _ = Q (n + 1) := by rw [hexp]; rfl

theorem Q_rec (n : ℕ) :
    2560 * (n + 1) ^ 2 * 8 ^ (n + 1) * (4096 ^ (n + 1) * 96 * (n + 1) * Q n ^ 2) ^ 4 ^ (n + 1) ≤
      Q (n + 1) := by
  refine le_trans ?_ (Q_rec_large n)
  gcongr <;> norm_num

theorem Q_ge_gapK {n : ℕ} (hn : 1 ≤ n) : 2560 * n ^ 2 * 8 ^ n * gapK n ^ 4 ^ n ≤ Q n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Q_rec m

theorem gapK_pos {n : ℕ} (hn : 1 ≤ n) : 0 < gapK n := by
  unfold gapK
  have := Qb_pos (n - 1)
  positivity

theorem gapK_le_Q {n : ℕ} (hn : 1 ≤ n) : gapK n ≤ Q n := by
  refine le_trans ?_ (Q_ge_gapK hn)
  calc gapK n = gapK n ^ 1 := (pow_one _).symm
    _ ≤ gapK n ^ 4 ^ n := Nat.pow_le_pow_right (gapK_pos hn) (Nat.one_le_pow _ _ (by norm_num))
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

theorem Q_dvd_succ (n : ℕ) : Q n ∣ Q (n + 1) := by
  unfold Q
  exact pow_dvd_pow 2 (Nat.pow_le_pow_right (by norm_num) (by nlinarith))

theorem Q_dvd {n m : ℕ} (h : n ≤ m) : Q n ∣ Q m := by
  induction m, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ m _ ih => exact ih.trans (Q_dvd_succ m)

theorem Q_mono {n m : ℕ} (h : n ≤ m) : Q n ≤ Q m := Nat.le_of_dvd (Q_pos m) (Q_dvd h)

theorem Qb_mono {n m : ℕ} (h : n ≤ m) : Qb n ≤ Qb m := Nat.pow_le_pow_left (Q_mono h) 2

theorem gap_pos {n : ℕ} (hn : 1 ≤ n) : 0 < gap n := by
  unfold gap
  have : (0 : ℝ) < gapK n := by exact_mod_cast gapK_pos hn
  positivity

theorem gap_le_one {n : ℕ} (hn : 1 ≤ n) : gap n ≤ 1 := by
  unfold gap
  have h1 : (1 : ℝ) ≤ gapK n := by exact_mod_cast gapK_pos hn
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h1)

/-- The inverse scale is far below the gap. -/
theorem Q_inv_mul {n : ℕ} (hn : 1 ≤ n) : ((Q n : ℝ))⁻¹ * (2560 * n ^ 2 * 8 ^ n) ≤ gap n := by
  have hK : (0 : ℝ) < gapK n := by exact_mod_cast gapK_pos hn
  have hQ : (0 : ℝ) < Q n := by exact_mod_cast Q_pos n
  have h : (2560 * (n : ℝ) ^ 2 * 8 ^ n) * (gapK n : ℝ) ^ 4 ^ n ≤ Q n := by
    exact_mod_cast Q_ge_gapK hn
  rw [gap, inv_pow, inv_mul_le_iff₀ hQ, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hK _)]
  exact h

theorem Q_inv_mul_large {n : ℕ} (hn : 1 ≤ n) :
    ((Q n : ℝ))⁻¹ * (10240 * n ^ 4 * 8 ^ n) ≤ gap n := by
  have hK : (0 : ℝ) < gapK n := by exact_mod_cast gapK_pos hn
  have hQ : (0 : ℝ) < Q n := by exact_mod_cast Q_pos n
  rw [gap, inv_pow, inv_mul_le_iff₀ hQ, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hK _)]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact_mod_cast Q_rec_large m

theorem width_le_Qb (n : ℕ) : n ≤ Qb (n-1) := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_one_sub_one]
    refine (Nat.lt_two_pow_self : m < 2^m).trans_le ?_
    refine (Nat.pow_le_pow_right (by norm_num : 0 < 2) ?_).trans (Q_le_Qb m)
    exact (Nat.lt_two_pow_self : m < 2^m).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by nlinarith : m ≤ m^2+3*m+5))

/-- The scale exceeds four times the norm of the bounded part of an interval. -/
theorem four_bound_le {n : ℕ} (hn : 1 ≤ n) :
    4 * ((n : ℝ) * (2 * (Qb (n - 1) : ℝ) + 5)) ≤ Q n := by
  have hq := Qb_pos (n - 1)
  have h1 : gapK n ≤ Q n := gapK_le_Q hn
  have h2 : 96 * (n * Qb (n - 1)) ≤ gapK n := by
    unfold gapK
    calc 96 * (n * Qb (n - 1)) = 1 * (96 * n * Qb (n - 1)) := by ring
      _ ≤ 4096 ^ n * (96 * n * Qb (n - 1)) := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by norm_num))
      _ = _ := by ring
  have h3 : n ≤ n * Qb (n - 1) := Nat.le_mul_of_pos_right _ hq
  have h4 : 4 * (n * (2 * Qb (n - 1) + 5)) ≤ Q n := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]
    omega
  exact_mod_cast h4

/-- The pinning scale exceeds twice the norm of the bounded part of an interval. -/
theorem two_bound_le {n : ℕ} (hn : 1 ≤ n) :
    2 * ((n : ℝ) * (2 * (Qb (n - 1) : ℝ) + 5)) + 1 ≤ Q n := by
  have hq := Qb_pos (n - 1)
  have h1 : gapK n ≤ Q n := gapK_le_Q hn
  have h2 : 96 * (n * Qb (n - 1)) ≤ gapK n := by
    unfold gapK
    calc 96 * (n * Qb (n - 1)) = 1 * (96 * n * Qb (n - 1)) := by ring
      _ ≤ 4096 ^ n * (96 * n * Qb (n - 1)) := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by norm_num))
      _ = _ := by ring
  have h3 : n ≤ n * Qb (n - 1) := Nat.le_mul_of_pos_right _ hq
  have h4 : 2 * (n * (2 * Qb (n - 1) + 5)) + 1 ≤ Q n := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]
    omega
  exact_mod_cast h4

/-- The arithmetic behind the probability of a small gap. -/
theorem gap_prob {n : ℕ} (hn : 1 ≤ n) :
    (2048 : ℝ) ^ n * (2 * ((n : ℝ) * (2 * (Qb (n - 1) : ℝ) + 5))) * (gapK n : ℝ)⁻¹ ≤
      (1 / 2 : ℝ) ^ n / 8 := by
  have hq : (2 : ℝ) ≤ Qb (n - 1) := by
    exact_mod_cast (show 2 ≤ Qb 0 by decide +kernel).trans (Qb_mono (Nat.zero_le _))
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK : (0 : ℝ) < gapK n := by exact_mod_cast gapK_pos hn
  have hp : (1 / 2 : ℝ) ^ n * 4096 ^ n = 2048 ^ n := by
    rw [← mul_pow]
    norm_num
  rw [← div_eq_mul_inv, div_le_iff₀ hK]
  have hc : (gapK n : ℝ) = 4096 ^ n * 96 * n * Qb (n - 1) := by
    unfold gapK
    push_cast
    ring
  rw [hc]
  have e : (1 / 2 : ℝ) ^ n / 8 * (4096 ^ n * 96 * n * Qb (n - 1)) =
      2048 ^ n * (12 * (n * Qb (n - 1))) := by
    rw [← hp]
    ring
  rw [e]
  have h2 : (0 : ℝ) < 2048 ^ n := by positivity
  have h3 : (n : ℝ) * 5 ≤ n * (4 * Qb (n - 1)) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith
  apply mul_le_mul_of_nonneg_left _ h2.le
  nlinarith

/-! ### Frozen sites -/

/-- A site is frozen at scale `N` if `|l| ≤ N^{-1/4}/2`. Nothing is frozen at scale `0`. -/
def frz (N : ℕ) (l : ℝ) : Prop := 1 ≤ N ∧ |l| ≤ ensembleCutLevel N

theorem cutLevel_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ensembleCutLevel n := by
  unfold ensembleCutLevel
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have := Real.rpow_pos_of_pos this (-(1 / 4 : ℝ))
  positivity

theorem cutLevel_inv_pow {n : ℕ} (hn : 1 ≤ n) : (ensembleCutLevel n)⁻¹ ^ 4 = 16 * (n : ℝ) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [ensembleCutLevel, inv_div, div_pow, ← Real.rpow_mul_natCast hn0.le]
  norm_num [Real.rpow_neg_one]

theorem le_cutLevel_iff {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl : l ≠ 0) :
    |l| ≤ ensembleCutLevel n ↔ n ≤ lev l := by
  have hl0 : 0 < |l| := abs_pos.mpr hl
  have hc := cutLevel_pos hn
  have hpow := cutLevel_inv_pow hn
  have he : ((2 * |l|)⁻¹) ^ 4 = |l|⁻¹ ^ 4 / 16 := by
    rw [mul_inv, mul_pow]
    norm_num
    ring
  unfold lev
  rw [Nat.le_floor_iff (by positivity), he]
  constructor
  · intro h
    have := pow_le_pow_left₀ (by positivity) (inv_anti₀ hl0 h) 4
    rw [hpow] at this
    linarith
  · intro h
    have h1 : (ensembleCutLevel n)⁻¹ ^ 4 ≤ |l|⁻¹ ^ 4 := by
      rw [hpow]
      linarith
    have h2 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
    exact (inv_le_inv₀ hc hl0).mp h2

theorem lev_zero : lev 0 = 0 := by simp [lev]

theorem frz_of_le {N n : ℕ} {l : ℝ} (h : frz N l) (hn : 1 ≤ n) (hnN : n ≤ N) : frz n l := by
  refine ⟨hn, ?_⟩
  by_cases hl : l = 0
  · rw [hl, abs_zero]
    exact (cutLevel_pos hn).le
  · exact (le_cutLevel_iff hn hl).mpr (hnN.trans ((le_cutLevel_iff h.1 hl).mp h.2))

/-! ### The site law -/

/-- The two single-site functions of the model and what every version of the proof needs of
them. The heavy part may depend on the site. What makes a frozen site a weak link is a
separate hypothesis: `Aligned` (the field is almost parallel to the coupling axis) or
`Strong` (the field is large and off resonance with its neighbours). -/
class Site where
  background : Background := Background.empty
  /-- the heavy part of the field magnitude at site `i`, as a function of `l` -/
  pin : ℕ → ℝ → ℝ
  /-- tangent of half the angle between the field axis and the `z` axis -/
  tilt : ℝ → ℝ
  pin_nonneg' : ∀ i l, 0 ≤ pin i l
  /-- at a frozen site the heavy part is a multiple of half the scale -/
  pin_of_frz' : ∀ (n i : ℕ) (l : ℝ), frz n l → ∃ m : ℕ, 2 * pin i l = m * Q n
  /-- at a site that is not frozen the heavy part is below the previous scale -/
  pin_le' : ∀ (n : ℕ), 1 ≤ n → ∀ (i : ℕ) (l : ℝ), ¬ frz n l → pin i l ≤ Qb (n - 1)
  tilt_nonneg' : ∀ l, 0 ≤ tilt l
  measurable_pin' : ∀ i, Measurable (pin i)
  measurable_tilt' : Measurable tilt
  /-- pairs of neighbouring site variables that count as a failure at scale `n` -/
  res : ℕ → Set (ℝ × ℝ)
  /-- such pairs are rare -/
  law_res' : ∀ (n o : ℕ), 1 ≤ n →
    WeakLink.law {ω | (WeakLink.bondVar ω o, WeakLink.bondVar ω (o + 1)) ∈ res n} ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n / (2 * n))

export Site (pin tilt)

variable [Site]

/-- The field of a frozen site is almost parallel to the coupling axis: the tilt is below
the inverse scale. -/
def Aligned : Prop := ∀ (n : ℕ) (l : ℝ), frz n l → 2 * tilt l ≤ ((Q n : ℝ))⁻¹

/-- The field of a frozen site is strong, in any direction, and differs from the heavy part
of the field of the next site unless the pair counts as a failure. -/
structure Strong : Prop where
  /-- a frozen site with a tilted axis has a heavy field -/
  pin_ne_zero : ∀ (n i : ℕ) (l : ℝ), frz n l → tilt l ≠ 0 → pin i l ≠ 0
  /-- neighbouring heavy fields of frozen sites differ -/
  pin_ne : ∀ (n i : ℕ) (l l' : ℝ), frz n l → frz n l' → (l, l') ∉ Site.res n →
    pin i l ≠ 0 → pin i l ≠ pin (i + 1) l'

/-- `z` component of the field axis. -/
def ca (l : ℝ) : ℝ := (1 - tilt l ^ 2) / (1 + tilt l ^ 2)

/-- `x` component of the field axis. -/
def cb (l : ℝ) : ℝ := 2 * tilt l / (1 + tilt l ^ 2)

/-- The signed magnitude of the field at site `i`. -/
def mag (ω : WeakLink.Disorder) (i : ℕ) : ℝ :=
  pin i (WeakLink.bondVar ω i) + WeakLink.field ω i 2

/-- The Hamiltonian: constant Ising coupling, all disorder in the tilted site fields. -/
def isingHamiltonian (L : ℕ) (ω : WeakLink.Disorder) : Op L :=
  ∑ i : Fin L,
    ((mag ω i.val : ℂ) • siteOp i (zeta (ca (WeakLink.bondVar ω i.val))
        (cb (WeakLink.bondVar ω i.val))) +
      if h : i.val + 1 < L then siteOp i (pauli 2) * siteOp ⟨i.val + 1, h⟩ (pauli 2) else 0)

theorem pin_nonneg (i : ℕ) (l : ℝ) : 0 ≤ pin i l := Site.pin_nonneg' i l

theorem pin_of_frz {n : ℕ} (i : ℕ) {l : ℝ} (h : frz n l) : ∃ m : ℕ, 2 * pin i l = m * Q n :=
  Site.pin_of_frz' n i l h

theorem pin_le_of_not_frz {n : ℕ} (hn : 1 ≤ n) (i : ℕ) {l : ℝ} (h : ¬ frz n l) :
    pin i l ≤ Qb (n - 1) :=
  Site.pin_le' n hn i l h

theorem tilt_nonneg (l : ℝ) : 0 ≤ tilt l := Site.tilt_nonneg' l

theorem abs_ca_le (l : ℝ) : |ca l| ≤ 1 := by
  unfold ca
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + tilt l ^ 2), div_le_one (by positivity),
    abs_le]
  constructor <;> nlinarith [sq_nonneg (tilt l)]

theorem cb_nonneg (l : ℝ) : 0 ≤ cb l := by
  unfold cb
  have := tilt_nonneg l
  positivity

theorem cb_le_one (l : ℝ) : cb l ≤ 1 := by
  unfold cb
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (tilt l - 1)]

theorem abs_cb_le (l : ℝ) : |cb l| ≤ 1 := by
  rw [abs_of_nonneg (cb_nonneg l)]
  exact cb_le_one l

/-- At a frozen site the transverse component of the axis is below the inverse scale. -/
theorem cb_le_of_frz (hA : Aligned) {n : ℕ} {l : ℝ} (h : frz n l) : cb l ≤ ((Q n : ℝ))⁻¹ := by
  have ht0 := tilt_nonneg l
  calc cb l ≤ 2 * tilt l := by
        unfold cb
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (tilt l)]
    _ ≤ _ := hA n l h

/-- An axis without tilt has no transverse component. -/
theorem cb_eq_zero_of_tilt {l : ℝ} (h : tilt l = 0) : cb l = 0 := by
  unfold cb
  rw [h]
  simp

/-! ### Measurability -/

theorem measurable_pin (i : ℕ) : Measurable (pin i : ℝ → ℝ) := Site.measurable_pin' i

theorem measurable_tilt : Measurable (tilt : ℝ → ℝ) := Site.measurable_tilt'

theorem measurable_ca : Measurable ca := by
  unfold ca
  exact (measurable_const.sub (measurable_tilt.pow_const 2)).div
    (measurable_const.add (measurable_tilt.pow_const 2))

theorem measurable_cb : Measurable cb := by
  unfold cb
  exact (measurable_const.mul measurable_tilt).div
    (measurable_const.add (measurable_tilt.pow_const 2))

omit [Site] in
theorem measurableSet_frz (N : ℕ) : MeasurableSet {l : ℝ | frz N l} := by
  by_cases hN : 1 ≤ N
  · have : {l : ℝ | frz N l} = {l : ℝ | |l| ≤ ensembleCutLevel N} := by
      ext l
      simp [frz, hN]
    rw [this]
    exact measurableSet_le measurable_id.abs measurable_const
  · have : {l : ℝ | frz N l} = ∅ := by
      ext l
      simp [frz, hN]
    rw [this]
    exact MeasurableSet.empty

end HeavyTail
