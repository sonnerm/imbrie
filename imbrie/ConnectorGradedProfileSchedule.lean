import imbrie.ConnectorGradedProfileFloor
import imbrie.ConnectorGradedProfileAmplitude
import imbrie.ConnectorGradedDepth

/-! # An explicit threshold schedule for the per-rotation floor law

Arithmetic check of `imbrie/t1_depth_check.md` (the "main inequality") against the Lean
hypotheses `Prof.FloorHyp` of the per-rotation floor law (`ConnectorGradedProfileFloor.lean`).

Schedule (`|γ| = exp (-t)`, mark exponent `c ≥ 0`, depth rate `a ≥ 0`):

* `Cc = 2^13 · 7 · sharperBase`, the per-unit-degree constant of the reading floor law;
* floor bases `seta t c j = exp (-(t c / cut j)) / (2 Cc) = exp (-(t c / cut j + slam))`,
  `slam = log (2 Cc)`;
* canonical caps `canonCap (seta t c) γ`;
* `sigma = 1 / (15 sharperBase)` (absolute), `stheta t c = seta t c 0 / (672 sharperBase)`
  (depends on `t`, `c` only: it must be `≥ |γ|` and `≤ η_k / (672 sharperBase)`).

Results.

* `floorHyp_schedule` (T1): if `(3a / log (15/8)) · log (2 Cc) + (101/7) c < 1` then for
  `t ≥ T = (114 + 11 log (2Cc)) / margin` every rotation `k ≤ a t / log (15/8) + 1` satisfies
  `FloorHyp … sigma (stheta t c) 1 k`, and both floor rates are `≤ 1/2`.
* `law_root_mark`, `law_reading_mark` (T2): the floor failure of rotation `k` (anchored at a
  site, resp. through a site) has probability `≤ 3·dressedK · 2^(-cut k) · exp (-t c)`;
  `K_sched_le`: `3·dressedK P (4·7·sharperBase·sigma) ≤ 48 ρ₀`.
* `instance_margin_pos` (T3): `a = 10^(-5)/(p+5)`, `c = 2·10^(-5)` satisfy the inequality.
* `cut_ge_exp`, `psrate_depth`, `rows_at_depth` (T4): `cut k ≥ exp (a t)` once
  `k ≥ a t / log (15/8)`; rows of the surrogate at rotation `k` are
  `≤ exp (-(t (margin + 8c) - (27 + 3 log (2Cc))))^degree`, degree `≥ cut k`.
-/

noncomputable section
open MBL Finset MeasureTheory
open scoped ENNReal
namespace ImbrieModel.GraphRotation.ConnectorGraded.Sched
open ImbrieModel.GraphRotation.ConnectorGraded.Prof
open ImbrieModel.GraphRotation.ConnectorGraded.CountSharper (sharperBase one_le_sharperBase)
open GraphPhysicalClasses
open EndpointPivot.Dressed (dressedK)

/-! ## Constants -/

/-- The per-unit-degree constant of the reading version of the floor law. -/
def Cc : ℝ := 2 ^ 13 * (7 * sharperBase)

/-- `log (2 Cc)`. -/
def slam : ℝ := Real.log (2 * Cc)

/-- The floor base of rotation `j`. -/
def seta (t c : ℝ) (j : ℕ) : ℝ := Real.exp (-(t * c / cut j)) / (2 * Cc)

/-- The slope constant (absolute). -/
def sigma : ℝ := 1 / (15 * sharperBase)

/-- The value constant: `η_0 / (672 sharperBase)`. -/
def stheta (t c : ℝ) : ℝ := seta t c 0 / (672 * sharperBase)

/-- The margin of the main inequality. -/
def margin (a c : ℝ) : ℝ := 1 - (3 * a / Real.log (15/8)) * Real.log (2 * Cc) - 101/7 * c

/-- The threshold in `t`. -/
def thresh (a c : ℝ) : ℝ := (114 + 11 * Real.log (2 * Cc)) / margin a c

theorem sharperBase_pos : 0 < sharperBase := Real.exp_pos _

theorem one_le_two_Cc : 1 ≤ 2 * Cc := by
  have := one_le_sharperBase
  unfold Cc
  nlinarith

theorem slam_nonneg : 0 ≤ slam := Real.log_nonneg one_le_two_Cc

theorem exp_ge (n : ℕ) : (2.7182818283 : ℝ) ^ n ≤ Real.exp n := by
  calc (2.7182818283 : ℝ) ^ n ≤ Real.exp 1 ^ n :=
        pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

theorem rpow_6144_le : (6144 : ℝ) ^ (15/7 : ℝ) ≤ Real.exp 27 := by
  have h := exp_ge 27
  push_cast at h
  calc (6144 : ℝ) ^ (15/7 : ℝ) ≤ (6144 : ℝ) ^ ((3 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 6144 ^ 3 := Real.rpow_natCast _ _
    _ ≤ (2.7182818283 : ℝ) ^ 27 := by norm_num
    _ ≤ _ := h

theorem seta_eq (t c : ℝ) (j : ℕ) : seta t c j = Real.exp (-(t * c / cut j + slam)) := by
  rw [neg_add, Real.exp_add, Real.exp_neg slam, slam,
    Real.exp_log (by linarith [one_le_two_Cc]), seta, div_eq_mul_inv]

theorem seta_eq_eta (t c : ℝ) : seta t c = Depth.eta 1 (fun j => t * c / cut j + slam) := by
  funext j
  rw [seta_eq]
  unfold Depth.eta
  rw [one_mul]

theorem seta_pos (t c : ℝ) (j : ℕ) : 0 < seta t c j := by
  rw [seta_eq]; exact Real.exp_pos _

theorem tc_div_nonneg {t c : ℝ} (htc : 0 ≤ t * c) (j : ℕ) : 0 ≤ t * c / cut j :=
  div_nonneg htc (Nat.cast_nonneg _)

theorem seta_le_one {t c : ℝ} (htc : 0 ≤ t * c) (j : ℕ) : seta t c j ≤ 1 := by
  rw [seta_eq, Real.exp_le_one_iff]
  have := tc_div_nonneg htc j
  have := slam_nonneg
  linarith

theorem tc_div_le {t c : ℝ} (htc : 0 ≤ t * c) (j : ℕ) : t * c / cut j ≤ t * c := by
  have h : (1 : ℝ) ≤ cut j := by exact_mod_cast cut_pos j
  exact div_le_self htc h

theorem seta_zero (t c : ℝ) : seta t c 0 = Real.exp (-(t * c + slam)) := by
  rw [seta_eq, first_cuts.1, Nat.cast_one, div_one]

theorem seta_ge_zero {t c : ℝ} (htc : 0 ≤ t * c) (j : ℕ) : seta t c 0 ≤ seta t c j := by
  rw [seta_zero, seta_eq, Real.exp_le_exp]
  have := tc_div_le htc j
  linarith

/-- The rate of the profile surrogate for the schedule. -/
theorem psrate_le {t c : ℝ} (htc : 0 ≤ t * c) (γ : ℝ) (k : ℕ) :
    psrate (seta t c) γ k ≤
      Real.exp 27 * |γ| * Real.exp (3 * (15/7 * (t * c) + k * slam)) := by
  unfold psrate
  rw [seta_eq_eta]
  refine (Depth.rate_exp_le (A := 6144) (by norm_num) zero_le_one
    (fun j => t * c / cut j + slam) γ k (Depth.sum_x_le htc slam k)).trans ?_
  rw [mul_one]
  gcongr
  exact rpow_6144_le

theorem psrate_le_exp {t c : ℝ} (htc : 0 ≤ t * c) {γ : ℝ} (hγ : |γ| = Real.exp (-t)) (k : ℕ) :
    psrate (seta t c) γ k ≤ Real.exp (27 - t + 3 * (15/7 * (t * c) + k * slam)) := by
  refine (psrate_le htc γ k).trans (le_of_eq ?_)
  rw [hγ, ← Real.exp_add, ← Real.exp_add]
  ring_nf

theorem sigma_ge : Real.exp (-65) ≤ sigma := by
  have h3 : (15 : ℝ) ≤ Real.exp 3 := by
    have h := exp_ge 3
    push_cast at h
    exact le_trans (by norm_num) h
  have e : Real.exp (-65) * Real.exp 33 * Real.exp 3 = Real.exp (-29) := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have e1 : Real.exp (-29) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have p1 := Real.exp_pos (-65)
  have p2 := Real.exp_pos 33
  rw [sigma, sharperBase, le_div_iff₀ (by positivity)]
  nlinarith [mul_pos p1 p2]

theorem stheta_ge (t c : ℝ) : Real.exp (-(t * c + slam) - 69) ≤ stheta t c := by
  have h7 : (672 : ℝ) ≤ Real.exp 7 := by
    have h := exp_ge 7
    push_cast at h
    exact le_trans (by norm_num) h
  have e : Real.exp (-(t * c + slam) - 69) * Real.exp 33 * Real.exp 7 =
      Real.exp (-(t * c + slam) - 29) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have e1 : Real.exp (-(t * c + slam) - 29) ≤ Real.exp (-(t * c + slam)) :=
    Real.exp_le_exp.mpr (by linarith)
  have p1 := Real.exp_pos (-(t * c + slam) - 69)
  have p2 := Real.exp_pos 33
  rw [stheta, seta_zero, sharperBase, le_div_iff₀ (by positivity)]
  nlinarith [mul_pos p1 p2]

/-! ## T1: the hypotheses of the floor law along the schedule -/

/-- The linear inequality behind every condition. -/
theorem key_of_thresh {a c t : ℝ} (hδ : 0 < margin a c) (ht : thresh a c ≤ t)
    {j : ℝ} (hj : j ≤ a * t / Real.log (15/8)) :
    (3 * j + 11) * slam + 101/7 * (t * c) + 114 ≤ t := by
  have hl : 0 < Real.log (15/8) := Real.log_pos (by norm_num)
  have h1 : 114 + 11 * slam ≤ t * margin a c := by
    rw [thresh, div_le_iff₀ hδ] at ht
    exact ht
  have e : t * margin a c = t - 3 * (a * t / Real.log (15/8)) * slam - 101/7 * (t * c) := by
    unfold margin slam
    ring
  have h2 : 3 * j * slam ≤ 3 * (a * t / Real.log (15/8)) * slam :=
    mul_le_mul_of_nonneg_right (by linarith) slam_nonneg
  linarith

theorem thresh_pos {a c : ℝ} (hδ : 0 < margin a c) : 0 < thresh a c := by
  have := slam_nonneg
  unfold thresh
  exact div_pos (by unfold slam at this; linarith) hδ

/-- The margin of the main inequality with the `η^6` slope condition:
`87/7 = 45/7 + 6` in place of `101/7 = 45/7 + 8`. -/
def margin6 (a c : ℝ) : ℝ := 1 - (3 * a / Real.log (15/8)) * Real.log (2 * Cc) - 87/7 * c

/-- The threshold in `t` with `η^6`. -/
def thresh6 (a c : ℝ) : ℝ := (108 + 9 * Real.log (2 * Cc)) / margin6 a c

/-- The `87/7` inequality is weaker than the `101/7` one. -/
theorem margin_le_margin6 {a c : ℝ} (hc : 0 ≤ c) : margin a c ≤ margin6 a c := by
  unfold margin margin6
  linarith

/-- The linear inequality behind every condition, `η^6` version. -/
theorem key6_of_thresh {a c t : ℝ} (hδ : 0 < margin6 a c) (ht : thresh6 a c ≤ t)
    {j : ℝ} (hj : j ≤ a * t / Real.log (15/8)) :
    (3 * j + 9) * slam + 87/7 * (t * c) + 108 ≤ t := by
  have hl : 0 < Real.log (15/8) := Real.log_pos (by norm_num)
  have h1 : 108 + 9 * slam ≤ t * margin6 a c := by
    rw [thresh6, div_le_iff₀ hδ] at ht
    exact ht
  have e : t * margin6 a c = t - 3 * (a * t / Real.log (15/8)) * slam - 87/7 * (t * c) := by
    unfold margin6 slam
    ring
  have h2 : 3 * j * slam ≤ 3 * (a * t / Real.log (15/8)) * slam :=
    mul_le_mul_of_nonneg_right (by linarith) slam_nonneg
  linarith

theorem thresh6_pos {a c : ℝ} (hδ : 0 < margin6 a c) : 0 < thresh6 a c := by
  have := slam_nonneg
  unfold thresh6
  exact div_pos (by unfold slam at this; linarith) hδ

/-- **T1, from the linear inequalities** (`η^6` slope condition). -/
theorem floorHyp_of_key6 {c t : ℝ} (hc : 0 ≤ c) (t0 : 0 < t) {γ : ℝ}
    (hγ : |γ| = Real.exp (-t)) {k : ℕ}
    (key0 : (3 * (0 : ℝ) + 9) * slam + 87/7 * (t * c) + 108 ≤ t)
    (keyj : ∀ j < k, (3 * (j : ℝ) + 9) * slam + 87/7 * (t * c) + 108 ≤ t) :
    FloorHyp (seta t c) (canonCap (seta t c) γ) γ sigma (stheta t c) 1 k := by
  have htc : 0 ≤ t * c := mul_nonneg t0.le hc
  have hl := slam_nonneg
  have hγ0 : γ ≠ 0 := by
    intro h
    rw [h, abs_zero] at hγ
    exact (Real.exp_pos (-t)).ne hγ
  obtain ⟨cpos, cmono, ccoup⟩ := canonCap_props (seta_pos t c) (seta_le_one htc) hγ0
  -- the cap bound in exponent form
  have capj : ∀ j, canonCap (seta t c) γ j ≤
      Real.exp (27 - t + 3 * (15/7 * (t * c) + ((j : ℝ) + 1) * slam)) := by
    intro j
    have := psrate_le_exp htc hγ (j+1)
    push_cast at this
    exact this
  refine ⟨seta_pos t c, seta_le_one htc, cpos, cmono, ccoup,
    by have := sharperBase_pos; unfold sigma; positivity,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- slope
    intro j hj
    have kj := keyj j hj
    have dle := tc_div_le htc j
    have s6 : seta t c j ^ 6 = Real.exp (6 * (-(t * c / cut j + slam))) := by
      rw [seta_eq, ← Real.exp_nat_mul]; norm_num
    rw [s6, div_le_iff₀ (Real.exp_pos _)]
    have c16 : (5013504 : ℝ) ≤ Real.exp 16 := by
      have h := exp_ge 16
      push_cast at h
      exact le_trans (by norm_num) h
    calc 5013504 * canonCap (seta t c) γ j ≤
          Real.exp 16 * Real.exp (27 - t + 3 * (15/7 * (t * c) + ((j : ℝ) + 1) * slam)) :=
          mul_le_mul c16 (capj j) (cpos j).le (Real.exp_pos _).le
      _ = Real.exp (16 + (27 - t + 3 * (15/7 * (t * c) + ((j : ℝ) + 1) * slam))) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (-65 + 6 * (-(t * c / cut j + slam))) := by
          rw [Real.exp_le_exp]
          linarith
      _ = Real.exp (-65) * Real.exp (6 * (-(t * c / cut j + slam))) := Real.exp_add _ _
      _ ≤ sigma * Real.exp (6 * (-(t * c / cut j + slam))) :=
          mul_le_mul_of_nonneg_right sigma_ge (Real.exp_pos _).le
  · -- slopeSmall
    have := sharperBase_pos
    rw [sigma]
    field_simp
    norm_num
  · -- θγ
    rw [hγ]
    refine le_trans ?_ (stheta_ge t c)
    rw [Real.exp_le_exp]
    linarith
  · -- θcap
    intro j hj
    have kj := keyj j hj
    have c6 : (6 : ℝ) ≤ Real.exp 2 := by
      have h := exp_ge 2
      push_cast at h
      exact le_trans (by norm_num) h
    refine le_trans ?_ (stheta_ge t c)
    calc 2 * (3 * canonCap (seta t c) γ j) = 6 * canonCap (seta t c) γ j := by ring
      _ ≤ Real.exp 2 * Real.exp (27 - t + 3 * (15/7 * (t * c) + ((j : ℝ) + 1) * slam)) :=
          mul_le_mul c6 (capj j) (cpos j).le (Real.exp_pos _).le
      _ = Real.exp (2 + (27 - t + 3 * (15/7 * (t * c) + ((j : ℝ) + 1) * slam))) :=
          (Real.exp_add _ _).symm
      _ ≤ _ := by
          rw [Real.exp_le_exp]
          linarith
  · -- valueSmall
    have := sharperBase_pos
    have h1 := seta_le_one htc 0
    have h0 := seta_pos t c 0
    have e : 7 * sharperBase * stheta t c = seta t c 0 / 96 := by
      rw [stheta]; field_simp; ring
    rw [e]
    linarith
  · -- near
    have := sharperBase_pos
    have e : 96 * (7 * sharperBase * stheta t c) ^ 1 = seta t c 0 := by
      rw [stheta]; field_simp; ring
    rw [e]
    exact seta_ge_zero htc k

/-- **T1, explicit form.** -/
theorem floorHyp_of_thresh {a c t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hδ : 0 < margin a c)
    (ht : thresh a c ≤ t) {γ : ℝ} (hγ : |γ| = Real.exp (-t)) {k : ℕ}
    (hk : (k : ℝ) ≤ a * t / Real.log (15/8) + 1) :
    FloorHyp (seta t c) (canonCap (seta t c) γ) γ sigma (stheta t c) 1 k := by
  have t0 : 0 < t := (thresh_pos hδ).trans_le ht
  have htc : 0 ≤ t * c := mul_nonneg t0.le hc
  have hl := slam_nonneg
  have key0 := key_of_thresh hδ ht (j := 0)
    (div_nonneg (mul_nonneg ha t0.le) (Real.log_pos (by norm_num)).le)
  have keyj : ∀ j < k, (3 * (j : ℝ) + 11) * slam + 101/7 * (t * c) + 114 ≤ t := by
    intro j hj
    refine key_of_thresh hδ ht ?_
    have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    linarith
  exact floorHyp_of_key6 hc t0 hγ (by linarith) (fun j hj => by linarith [keyj j hj])

/-- **T1, explicit form, under the weaker `87/7` inequality.** -/
theorem floorHyp_of_thresh6 {a c t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hδ : 0 < margin6 a c)
    (ht : thresh6 a c ≤ t) {γ : ℝ} (hγ : |γ| = Real.exp (-t)) {k : ℕ}
    (hk : (k : ℝ) ≤ a * t / Real.log (15/8) + 1) :
    FloorHyp (seta t c) (canonCap (seta t c) γ) γ sigma (stheta t c) 1 k := by
  have t0 : 0 < t := (thresh6_pos hδ).trans_le ht
  have key0 := key6_of_thresh hδ ht (j := 0)
    (div_nonneg (mul_nonneg ha t0.le) (Real.log_pos (by norm_num)).le)
  have keyj : ∀ j < k, (3 * (j : ℝ) + 9) * slam + 87/7 * (t * c) + 108 ≤ t := by
    intro j hj
    refine key6_of_thresh hδ ht ?_
    have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    linarith
  exact floorHyp_of_key6 hc t0 hγ key0 keyj

/-- The floor rate of the reading law: `prate (7 sharperBase) η_k 1 = exp (-(t c / cut k)) / 2`. -/
theorem prate_reading_eq (t c : ℝ) (k : ℕ) :
    prate (7 * sharperBase) (seta t c k) 1 = Real.exp (-(t * c / cut k)) / 2 := by
  have := sharperBase_pos
  rw [prate_one, seta]
  unfold Cc
  field_simp

theorem prate_reading_le {t c : ℝ} (htc : 0 ≤ t * c) (k : ℕ) :
    prate (7 * sharperBase) (seta t c k) 1 ≤ 1/2 := by
  rw [prate_reading_eq]
  have : Real.exp (-(t * c / cut k)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith [tc_div_nonneg htc k]
  linarith

theorem prate_root_le_reading (t c : ℝ) (k : ℕ) :
    prate sharperBase (seta t c k) 1 ≤ prate (7 * sharperBase) (seta t c k) 1 := by
  rw [prate_one, prate_one]
  have := sharperBase_pos
  have := seta_pos t c k
  nlinarith

/-- **T1.** Under the strict main inequality there is a threshold `T` (depending on `a`, `c`
only) beyond which every rotation up to depth `a t / log (15/8) + 1` satisfies the
hypotheses of the per-rotation floor law, with both floor rates `≤ 1/2`. -/
theorem floorHyp_schedule {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hac : (3 * a / Real.log (15/8)) * Real.log (2 * Cc) + 101/7 * c < 1) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T, ∀ γ : ℝ, |γ| = Real.exp (-t) → ∀ k : ℕ,
      (k : ℝ) ≤ a * t / Real.log (15/8) + 1 →
      FloorHyp (seta t c) (canonCap (seta t c) γ) γ sigma (stheta t c) 1 k ∧
        prate sharperBase (seta t c k) 1 ≤ 1/2 ∧ prate (7 * sharperBase) (seta t c k) 1 ≤ 1/2 := by
  have hδ : 0 < margin a c := by unfold margin; linarith
  refine ⟨thresh a c, thresh_pos hδ, fun t ht γ hγ k hk => ?_⟩
  have htc : 0 ≤ t * c := mul_nonneg ((thresh_pos hδ).le.trans ht) hc
  exact ⟨floorHyp_of_thresh ha hc hδ ht hγ hk,
    (prate_root_le_reading t c k).trans (prate_reading_le htc k), prate_reading_le htc k⟩

/-! ## T2: the mark probability -/

theorem prate_pow_le (t c : ℝ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : B ≤ 7 * sharperBase) (k : ℕ) :
    prate B (seta t c k) 1 ^ cut k ≤ (1/2) ^ cut k * Real.exp (-(t * c)) := by
  have r0 : 0 ≤ prate B (seta t c k) 1 := prate_nonneg hB0 (seta_pos t c k).le 1
  have r1 : prate B (seta t c k) 1 ≤ prate (7 * sharperBase) (seta t c k) 1 := by
    rw [prate_one, prate_one]
    have := seta_pos t c k
    nlinarith
  have hn : (cut k : ℝ) ≠ 0 := by have := cut_pos k; positivity
  have e : prate (7 * sharperBase) (seta t c k) 1 ^ cut k = (1/2) ^ cut k * Real.exp (-(t * c)) := by
    rw [prate_reading_eq, div_eq_mul_one_div, mul_pow, ← Real.exp_nat_mul, mul_comm]
    congr 2
    field_simp
  have := pow_le_pow_left₀ r0 r1 (cut k)
  rwa [e] at this

/-- The final constant. -/
theorem K_sched_le (P : DisorderLaw) :
    3 * dressedK P (4 * (7 * sharperBase * sigma)) ≤ 48 * (P.densityBound : ℝ≥0∞) := by
  have e : 4 * (7 * sharperBase * sigma) = 28/15 := by
    have := sharperBase_pos
    rw [sigma]; field_simp; norm_num
  rw [e, dressedK]
  have h : ENNReal.ofReal (1 / (2 - 28/15)) ≤ 8 := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  calc 3 * (2 * (P.densityBound : ℝ≥0∞) * ENNReal.ofReal (1 / (2 - 28/15))) ≤
        3 * (2 * (P.densityBound : ℝ≥0∞) * 8) := by gcongr
    _ = 48 * (P.densityBound : ℝ≥0∞) := by ring

theorem ofReal_three_mul (x : ℝ) (K : ℝ≥0∞) :
    K * ENNReal.ofReal (3 * x) = 3 * K * ENNReal.ofReal x := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  ring

/-- **T2, anchored.** -/
theorem law_root_mark (P : DisorderLaw) {a c t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hδ : 0 < margin a c) (ht : thresh a c ≤ t) {γ : ℝ} (hγ : |γ| = Real.exp (-t)) {k : ℕ}
    (hk : (k : ℝ) ≤ a * t / Real.log (15/8) + 1) (o : ℤ) (L N : ℕ) (z : Fin L) :
    law P (PRootFail (seta t c) (canonCap (seta t c) γ) γ o L N k z) ≤
      3 * dressedK P (4 * (7 * sharperBase * sigma)) *
        ENNReal.ofReal ((1/2) ^ cut k * Real.exp (-(t * c))) := by
  have htc : 0 ≤ t * c := mul_nonneg ((thresh_pos hδ).le.trans ht) hc
  have H := floorHyp_of_thresh ha hc hδ ht hγ hk
  have hρ := (prate_root_le_reading t c k).trans (prate_reading_le htc k)
  refine (plaw_floor_fail_root_closed _ _ γ o L N P H hρ z).trans ?_
  rw [← ofReal_three_mul]
  gcongr
  exact prate_pow_le t c _ sharperBase_pos.le (by linarith [sharperBase_pos]) k

/-- **T2, through a site.** -/
theorem law_reading_mark (P : DisorderLaw) {a c t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hδ : 0 < margin a c) (ht : thresh a c ≤ t) {γ : ℝ} (hγ : |γ| = Real.exp (-t)) {k : ℕ}
    (hk : (k : ℝ) ≤ a * t / Real.log (15/8) + 1) (o : ℤ) (L N x : ℕ) :
    law P (PReadingFail (seta t c) (canonCap (seta t c) γ) γ o L N k x) ≤
      3 * dressedK P (4 * (7 * sharperBase * sigma)) *
        ENNReal.ofReal ((1/2) ^ cut k * Real.exp (-(t * c))) := by
  have htc : 0 ≤ t * c := mul_nonneg ((thresh_pos hδ).le.trans ht) hc
  have H := floorHyp_of_thresh ha hc hδ ht hγ hk
  refine (plaw_floor_fail_reading_closed _ _ γ o L N P H (prate_reading_le htc k) x).trans ?_
  rw [← ofReal_three_mul]
  gcongr
  exact prate_pow_le t c _ (by linarith [sharperBase_pos]) le_rfl k

/-! ## T3: the instance for the target rate -/

/-- `log (2 Cc) = log 114688 + 33 ≤ 45`. -/
theorem slam_le_45 : Real.log (2 * Cc) ≤ 45 := by
  have h12 : (114688 : ℝ) ≤ Real.exp 12 := by
    have h := exp_ge 12
    push_cast at h
    exact le_trans (by norm_num) h
  have e : 2 * Cc = 114688 * Real.exp 33 := by unfold Cc sharperBase; ring
  rw [e, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have : Real.log 114688 ≤ 12 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; exact h12
  linarith

theorem slam_le : Real.log (2 * Cc) ≤ 74 := by
  linarith [slam_le_45]

theorem log_15_8_ge : 1/2 ≤ Real.log (15/8) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have e : Real.exp (1/2) * Real.exp (1/2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_one_lt_d9
  have p := Real.exp_pos (1/2)
  nlinarith

/-- **T3.** For every tail power `p`, `a = 10^(-5)/(p+5)` and `c = 2·10^(-5)` satisfy the
strict main inequality. -/
theorem instance_ok (p : ℕ) :
    (3 * ((1/100000) / ((p : ℝ) + 5)) / Real.log (15/8)) * Real.log (2 * Cc) +
      101/7 * (2/100000) < 1 := by
  set a : ℝ := (1/100000) / ((p : ℝ) + 5) with ha
  have p0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have a0 : 0 ≤ a := by positivity
  have a1 : a ≤ 1/500000 := by
    rw [ha, div_le_iff₀ (by positivity)]; nlinarith
  have hl := log_15_8_ge
  have hlp : 0 < Real.log (15/8) := by linarith
  have q : 3 * a / Real.log (15/8) ≤ 6 * a := by
    rw [div_le_iff₀ hlp]; nlinarith
  have s := slam_le
  have s0 : 0 ≤ Real.log (2 * Cc) := slam_nonneg
  have : 3 * a / Real.log (15/8) * Real.log (2 * Cc) ≤ 6 * a * 74 := by
    calc _ ≤ 6 * a * Real.log (2 * Cc) := mul_le_mul_of_nonneg_right q s0
      _ ≤ 6 * a * 74 := mul_le_mul_of_nonneg_left s (by positivity)
  linarith

theorem instance_margin_pos (p : ℕ) :
    0 < margin ((1/100000) / ((p : ℝ) + 5)) (2/100000) := by
  have := instance_ok p
  unfold margin
  linarith

/-- **Non-vacuity.** For every tail power `p`, at `t = T`, `γ = exp (-t)` and every rotation
up to the depth bound, `FloorHyp` holds. -/
theorem schedule_nonvacuous (p : ℕ) :
    let a : ℝ := (1/100000) / ((p : ℝ) + 5)
    let c : ℝ := 2/100000
    let t := thresh a c
    0 < t ∧ Real.exp (-t) ≠ 0 ∧ ∀ k : ℕ, (k : ℝ) ≤ a * t / Real.log (15/8) + 1 →
      FloorHyp (seta t c) (canonCap (seta t c) (Real.exp (-t))) (Real.exp (-t)) sigma
        (stheta t c) 1 k := by
  intro a c t
  have hδ := instance_margin_pos p
  refine ⟨thresh_pos hδ, (Real.exp_pos _).ne', fun k hk => ?_⟩
  exact floorHyp_of_thresh (by positivity) (by norm_num) hδ le_rfl
    (abs_of_pos (Real.exp_pos _)) hk

/-! ## T4: the depth reaches the scale -/

theorem pow_le_cut (k : ℕ) : (15/8 : ℝ) ^ k ≤ cut k := by
  have h : ((15/8 : ℚ) ^ k : ℚ) ≤ (cut k : ℚ) := Nat.le_ceil _
  have := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at this
  exact this

/-- `cut k ≥ exp (a t)` once `k ≥ a t / log (15/8)`. -/
theorem cut_ge_exp {a t : ℝ} {k : ℕ} (hk : a * t / Real.log (15/8) ≤ k) :
    Real.exp (a * t) ≤ cut k := by
  have hl : 0 < Real.log (15/8) := Real.log_pos (by norm_num)
  refine le_trans ?_ (pow_le_cut k)
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 15/8), ← Real.exp_nat_mul, Real.exp_le_exp]
  rw [div_le_iff₀ hl] at hk
  linarith

/-- The surrogate rate at depth `k ≤ a t / log (15/8) + 1`. -/
theorem psrate_depth {a c t : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) {γ : ℝ}
    (hγ : |γ| = Real.exp (-t)) {k : ℕ} (hk : (k : ℝ) ≤ a * t / Real.log (15/8) + 1) :
    psrate (seta t c) γ k ≤
      Real.exp (-(t * (margin a c + 8 * c) - (27 + 3 * Real.log (2 * Cc)))) := by
  have htc : 0 ≤ t * c := mul_nonneg ht hc
  refine (psrate_le_exp htc hγ k).trans ?_
  rw [Real.exp_le_exp]
  have e : t * (margin a c + 8 * c) =
      t - 3 * (a * t / Real.log (15/8)) * slam - 45/7 * (t * c) := by
    unfold margin slam
    ring
  have h2 : (k : ℝ) * slam ≤ (a * t / Real.log (15/8) + 1) * slam :=
    mul_le_mul_of_nonneg_right hk slam_nonneg
  have e2 : slam = Real.log (2 * Cc) := rfl
  rw [← e2]
  nlinarith

/-- **Rows at depth**, at every sample with `|transverse| ≤ 1`: every row of the surrogate at
rotation `k` has degree `≥ cut k` and is `≤ q^degree`,
`q = exp (-(t (margin + 8c) - (27 + 3 log (2Cc))))`; past the threshold `q ≤ 1`, so the row is
`≤ q^(cut k)`. -/
theorem rows_at_depth {a c t : ℝ} (hc : 0 ≤ c) (hδ : 0 < margin a c)
    (ht : thresh a c ≤ t) {γ : ℝ} (hγ : |γ| = Real.exp (-t)) {k : ℕ}
    (hk : (k : ℝ) ≤ a * t / Real.log (15/8) + 1) (ω : Disorder)
    (hω : ∀ z, |transverse ω z| ≤ 1) (o : ℤ) (L N : ℕ) (i : (cfamily L N k).Label)
    (s : Config L) :
    cut k ≤ (cfamily L N k).degree i ∧
    |(psnap (seta t c) (canonCap (seta t c) γ) γ ω o L N k).rows i s| ≤
      Real.exp (-(t * (margin a c + 8 * c) - (27 + 3 * Real.log (2 * Cc)))) ^ cut k := by
  have t0 : 0 < t := (thresh_pos hδ).trans_le ht
  have htc : 0 ≤ t * c := mul_nonneg t0.le hc
  have hγ0 : γ ≠ 0 := by
    intro h
    rw [h, abs_zero] at hγ
    exact (Real.exp_pos (-t)).ne hγ
  have cp := (canonCap_props (seta_pos t c) (seta_le_one htc) hγ0).1
  have rb := (psurr_bound (seta_pos t c) (seta_le_one htc) cp γ ω o L N hω k).1 i s
  have dk : cut k ≤ (cfamily L N k).degree i := clower L N k i
  set q := Real.exp (-(t * (margin a c + 8 * c) - (27 + 3 * Real.log (2 * Cc))))
  have q1 : q ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have e : t * (margin a c + 8 * c) =
        t - 3 * (a * t / Real.log (15/8)) * slam - 45/7 * (t * c) := by
      unfold margin slam
      ring
    have h1 : 114 + 11 * slam ≤ t * margin a c := by
      rw [thresh, div_le_iff₀ hδ] at ht
      exact ht
    have : 8 * (t * c) = t * (8 * c) := by ring
    have hs := slam_nonneg
    have e2 : slam = Real.log (2 * Cc) := rfl
    rw [← e2]
    nlinarith
  have r0 : 0 ≤ psrate (seta t c) γ k :=
    Amplitude.rate_nonneg (pprofile (seta_pos t c) (seta_le_one htc)) γ k
  refine ⟨dk, rb.trans ?_⟩
  calc psrate (seta t c) γ k ^ (cfamily L N k).degree i ≤ q ^ (cfamily L N k).degree i :=
        pow_le_pow_left₀ r0 (psrate_depth t0.le hc hγ hk) _
    _ ≤ q ^ cut k := pow_le_pow_of_le_one (Real.exp_pos _).le q1 dk

/-! ## The `η^6` versions (margin `87/7`) -/

/-- **T2, anchored**, under `0 < margin6`, `thresh6 ≤ t`. -/
theorem law_root_mark6 (P : DisorderLaw) {a c t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hδ : 0 < margin6 a c) (ht : thresh6 a c ≤ t) {γ : ℝ} (hγ : |γ| = Real.exp (-t)) {k : ℕ}
    (hk : (k : ℝ) ≤ a * t / Real.log (15/8) + 1) (o : ℤ) (L N : ℕ) (z : Fin L) :
    law P (PRootFail (seta t c) (canonCap (seta t c) γ) γ o L N k z) ≤
      3 * dressedK P (4 * (7 * sharperBase * sigma)) *
        ENNReal.ofReal ((1/2) ^ cut k * Real.exp (-(t * c))) := by
  have htc : 0 ≤ t * c := mul_nonneg ((thresh6_pos hδ).le.trans ht) hc
  have H := floorHyp_of_thresh6 ha hc hδ ht hγ hk
  have hρ := (prate_root_le_reading t c k).trans (prate_reading_le htc k)
  refine (plaw_floor_fail_root_closed _ _ γ o L N P H hρ z).trans ?_
  rw [← ofReal_three_mul]
  gcongr
  exact prate_pow_le t c _ sharperBase_pos.le (by linarith [sharperBase_pos]) k

/-- **T2, through a site**, under `0 < margin6`, `thresh6 ≤ t`. -/
theorem law_reading_mark6 (P : DisorderLaw) {a c t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hδ : 0 < margin6 a c) (ht : thresh6 a c ≤ t) {γ : ℝ} (hγ : |γ| = Real.exp (-t)) {k : ℕ}
    (hk : (k : ℝ) ≤ a * t / Real.log (15/8) + 1) (o : ℤ) (L N x : ℕ) :
    law P (PReadingFail (seta t c) (canonCap (seta t c) γ) γ o L N k x) ≤
      3 * dressedK P (4 * (7 * sharperBase * sigma)) *
        ENNReal.ofReal ((1/2) ^ cut k * Real.exp (-(t * c))) := by
  have htc : 0 ≤ t * c := mul_nonneg ((thresh6_pos hδ).le.trans ht) hc
  have H := floorHyp_of_thresh6 ha hc hδ ht hγ hk
  refine (plaw_floor_fail_reading_closed _ _ γ o L N P H (prate_reading_le htc k) x).trans ?_
  rw [← ofReal_three_mul]
  gcongr
  exact prate_pow_le t c _ (by linarith [sharperBase_pos]) le_rfl k

/-- The surrogate rate at depth `k ≤ a t / log (15/8) + 1`, `η^6` version. -/
theorem psrate_depth6 {a c t : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) {γ : ℝ}
    (hγ : |γ| = Real.exp (-t)) {k : ℕ} (hk : (k : ℝ) ≤ a * t / Real.log (15/8) + 1) :
    psrate (seta t c) γ k ≤
      Real.exp (-(t * (margin6 a c + 6 * c) - (27 + 3 * Real.log (2 * Cc)))) := by
  have htc : 0 ≤ t * c := mul_nonneg ht hc
  refine (psrate_le_exp htc hγ k).trans ?_
  rw [Real.exp_le_exp]
  have e : t * (margin6 a c + 6 * c) =
      t - 3 * (a * t / Real.log (15/8)) * slam - 45/7 * (t * c) := by
    unfold margin6 slam
    ring
  have h2 : (k : ℝ) * slam ≤ (a * t / Real.log (15/8) + 1) * slam :=
    mul_le_mul_of_nonneg_right hk slam_nonneg
  have e2 : slam = Real.log (2 * Cc) := rfl
  rw [← e2]
  nlinarith

/-- **Rows at depth**, `η^6` version: the bound is `q^(cut k)` with
`q = exp (-(t (margin6 + 6c) - (27 + 3 log (2Cc))))`. -/
theorem rows_at_depth6 {a c t : ℝ} (hc : 0 ≤ c) (hδ : 0 < margin6 a c)
    (ht : thresh6 a c ≤ t) {γ : ℝ} (hγ : |γ| = Real.exp (-t)) {k : ℕ}
    (hk : (k : ℝ) ≤ a * t / Real.log (15/8) + 1) (ω : Disorder)
    (hω : ∀ z, |transverse ω z| ≤ 1) (o : ℤ) (L N : ℕ) (i : (cfamily L N k).Label)
    (s : Config L) :
    cut k ≤ (cfamily L N k).degree i ∧
    |(psnap (seta t c) (canonCap (seta t c) γ) γ ω o L N k).rows i s| ≤
      Real.exp (-(t * (margin6 a c + 6 * c) - (27 + 3 * Real.log (2 * Cc)))) ^ cut k := by
  have t0 : 0 < t := (thresh6_pos hδ).trans_le ht
  have htc : 0 ≤ t * c := mul_nonneg t0.le hc
  have hγ0 : γ ≠ 0 := by
    intro h
    rw [h, abs_zero] at hγ
    exact (Real.exp_pos (-t)).ne hγ
  have cp := (canonCap_props (seta_pos t c) (seta_le_one htc) hγ0).1
  have rb := (psurr_bound (seta_pos t c) (seta_le_one htc) cp γ ω o L N hω k).1 i s
  have dk : cut k ≤ (cfamily L N k).degree i := clower L N k i
  set q := Real.exp (-(t * (margin6 a c + 6 * c) - (27 + 3 * Real.log (2 * Cc))))
  have q1 : q ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have e : t * (margin6 a c + 6 * c) =
        t - 3 * (a * t / Real.log (15/8)) * slam - 45/7 * (t * c) := by
      unfold margin6 slam
      ring
    have h1 : 108 + 9 * slam ≤ t * margin6 a c := by
      rw [thresh6, div_le_iff₀ hδ] at ht
      exact ht
    have : 6 * (t * c) = t * (6 * c) := by ring
    have hs := slam_nonneg
    have e2 : slam = Real.log (2 * Cc) := rfl
    rw [← e2]
    nlinarith
  have r0 : 0 ≤ psrate (seta t c) γ k :=
    Amplitude.rate_nonneg (pprofile (seta_pos t c) (seta_le_one htc)) γ k
  refine ⟨dk, rb.trans ?_⟩
  calc psrate (seta t c) γ k ^ (cfamily L N k).degree i ≤ q ^ (cfamily L N k).degree i :=
        pow_le_pow_left₀ r0 (psrate_depth6 t0.le hc hγ hk) _
    _ ≤ q ^ cut k := pow_le_pow_of_le_one (Real.exp_pos _).le q1 dk

end ImbrieModel.GraphRotation.ConnectorGraded.Sched
