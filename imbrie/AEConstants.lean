import imbrie.BirthConstruction

/-! Scalar arithmetic for Briefing AE. These lemmas do not assert the inventory or norm
induction for the run; in particular the envelope in `inventory_product_bound` is a hypothesis. -/

noncomputable section
namespace ImbrieModel.AEConstants
open Finset ImbrieModel.Birth.Stage

/-- The growth factor in the proposed inventory induction. -/
def inventoryD (D C : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  D * Real.exp (∑ k ∈ range n, C * Real.log (Real.exp 1 * a k) / a k)

/-- A finite envelope for the logarithmic increments gives one bound for every stage. -/
theorem inventory_product_bound {D C M : ℝ} {a : ℕ → ℝ}
    (hD : 0 ≤ D) (hM : ∀ n, (∑ k ∈ range n,
      C * Real.log (Real.exp 1 * a k) / a k) ≤ M) (n : ℕ) :
    inventoryD D C a n ≤ D * Real.exp M := by
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hM n)) hD

/-- An exponential envelope on the actual increments produces a concrete, stage-uniform
constant. Establishing the envelope from the rounded schedule is a separate hypothesis. -/
theorem inventory_geometric_bound {D C K r : ℝ} {a : ℕ → ℝ}
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hr : 0 ≤ r) (hr1 : r < 1)
    (hinc : ∀ k, C * Real.log (Real.exp 1 * a k) / a k ≤ K * r ^ k) (n : ℕ) :
    inventoryD D C a n ≤ D * Real.exp (K / (1-r)) := by
  apply inventory_product_bound hD (M := K / (1-r))
  intro m
  calc
    (∑ k ∈ range m, C * Real.log (Real.exp 1 * a k) / a k) ≤
        ∑ k ∈ range m, K * r ^ k := Finset.sum_le_sum (fun k _ => hinc k)
    _ = K * ∑ k ∈ range m, r ^ k := by rw [Finset.mul_sum]
    _ ≤ K * (1-r)⁻¹ := mul_le_mul_of_nonneg_left
      (((summable_geometric_of_lt_one hr hr1).sum_le_tsum (range m)
        (fun _ _ => by positivity)).trans_eq (tsum_geometric_of_lt_one hr hr1)) hK
    _ = K / (1-r) := by rw [div_eq_mul_inv]

/-- The proposed inventory factor stays positive. -/
theorem inventoryD_pos {D C : ℝ} {a : ℕ → ℝ} (hD : 0 < D) (n : ℕ) :
    0 < inventoryD D C a n := mul_pos hD (Real.exp_pos _)

/-- The rounded witness schedule has a geometric envelope, hence a finite common
inventory growth bound for every nonnegative counting constant. -/
theorem witness_inventory_bound {D C : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C) (n : ℕ) :
    inventoryD D C (fun k => (ImbrieModel.Birth.Geometry.Schedule.witness.L k : ℝ)) n ≤
      D * Real.exp ((3*C) / (1 - Real.sqrt (2/3))) := by
  let r : ℝ := Real.sqrt (2/3)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := by
    have hsq : r^2 = 2/3 := Real.sq_sqrt (by norm_num)
    nlinarith
  apply inventory_geometric_bound hD (by positivity : 0 ≤ 3*C) hr hr1
  intro k
  let a : ℝ := (ImbrieModel.Birth.Geometry.Schedule.witness.L k : ℝ)
  have ha : (3/2 : ℝ)^k ≤ a := by
    have h := Nat.le_ceil (100 * (3/2 : ℝ)^k)
    change 100 * (3/2 : ℝ)^k ≤ a at h
    have hp : 0 ≤ (3/2 : ℝ)^k := by positivity
    linarith
  have ha1 : 1 ≤ a := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3/2)).trans ha
  have sap : 0 < Real.sqrt a := Real.sqrt_pos.2 (by linarith)
  have hsqa : (Real.sqrt a)^2 = a := Real.sq_sqrt (by linarith)
  have hlog : Real.log (Real.exp 1 * a) ≤ 3 * Real.sqrt a := by
    have hl := Real.log_le_sub_one_of_pos sap
    rw [Real.log_sqrt (by linarith : 0 ≤ a)] at hl
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (by linarith : 0 < a)), Real.log_exp]
    have hs : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
    linarith
  have hroot : (Real.sqrt (3/2))^k ≤ Real.sqrt a := by
    have hp : 0 ≤ (Real.sqrt (3/2))^k := by positivity
    have hsq : ((Real.sqrt (3/2))^k)^2 = (3/2 : ℝ)^k := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    nlinarith
  have hrmul : Real.sqrt (3/2) * r = 1 := by
    dsimp [r]
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3/2)]
    norm_num
  have hrpow : 1 ≤ Real.sqrt a * r^k := by
    have h := mul_le_mul_of_nonneg_right hroot (pow_nonneg hr k)
    rw [← mul_pow, hrmul, one_pow] at h
    exact h
  have hdiv : 3 / Real.sqrt a ≤ 3 * r^k := by
    apply (div_le_iff₀ sap).2
    nlinarith
  have hfrac : Real.log (Real.exp 1 * a) / a ≤ 3 * r^k := by
    have h := (div_le_div_iff_of_pos_right (show 0 < a by linarith)).2 hlog
    have heq : 3 * Real.sqrt a / a = 3 / Real.sqrt a := by
      field_simp
      nlinarith
    rw [heq] at h
    exact h.trans hdiv
  change C * Real.log (Real.exp 1 * a) / a ≤ 3 * C * r^k
  calc
    C * Real.log (Real.exp 1 * a) / a = C * (Real.log (Real.exp 1 * a) / a) := by ring
    _ ≤ C * (3 * r^k) := mul_le_mul_of_nonneg_left hfrac hC
    _ = 3 * C * r^k := by ring

/-- A geometric grade tail is small when its rate is strictly below one. -/
theorem grade_tail {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (g N : ℕ) :
    (∑ j ∈ range N, ρ ^ (g+j)) ≤ ρ ^ g / (1-ρ) := by
  simp_rw [pow_add, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left
    (((summable_geometric_of_lt_one hρ hρ1).sum_le_tsum (range N)
      (fun _ _ => by positivity)).trans_eq (tsum_geometric_of_lt_one hρ hρ1))
    (pow_nonneg hρ _)).trans_eq (by simp [div_eq_mul_inv])

/-- The crowded margin used by the manuscript, with the beta value of the witnesses. -/
def crowdedMargin (B β κ : ℝ) : Prop := (B-1)*(1-β) > 3+3*κ

theorem original_margin_fails : ¬ crowdedMargin 2 (9/10) (1/4) := by
  norm_num [crowdedMargin]

theorem original_margin_iff (B : ℝ) : crowdedMargin B (9/10) (1/4) ↔ 77/2 < B := by
  unfold crowdedMargin
  constructor <;> intro h <;> linarith

theorem margin_40 : crowdedMargin 40 (9/10) (1/4) := by
  norm_num [crowdedMargin]

/-- Scalar rate after inserting the manuscript's auxiliary reserve. -/
theorem rate_lt_one {D Γ : ℝ} (hD : 0 < D) (hΓ : 0 ≤ Γ)
    (hsmall : Γ < 1 / D) : 0 ≤ D * Γ ∧ D * Γ < 1 := by
  constructor
  · positivity
  · have := (lt_div_iff₀ hD).mp hsmall
    nlinarith

theorem margin_of_ge {B : ℝ} (hB : 40 ≤ B) : crowdedMargin B (9/10) (1/4) :=
  (original_margin_iff B).2 (by linarith)

/-! ## The coupling exponent as a parameter

The weak rate is `Γ = |γ|/ε = t^M` with `ε = t^20` and `|γ| = t^(M+20)`, for a natural `M` with
`780 ≤ M`. The manuscript's exponent is `B = M/20+1`, so `M = 780` is `B = 40` and `M = 1020` is
`B = 52`; every natural `B ≥ 40` is `M = 20*(B-1)`. The exponent is not an argument of the
family: it is read off `t` and `γ` (`gexpOf`), so the installed signatures do not change. -/

/-- The coupling is a power `t^(M+20)` with `780 ≤ M`, that is `|γ| = ε^B` with `ε = t^20` and
`B = M/20+1 ≥ 40`. The installed calibration is `M = 780`. -/
def Coupled (t γ : ℝ) : Prop := ∃ M : ℕ, 780 ≤ M ∧ |γ| = t^(M+20)

open Classical in
/-- The exponent of `Γ` read off the pair `(t, γ)`: the least admissible one, and `780` outside
the family. For `0 < t < 1` it is the only one (`gexpOf_eq`). -/
def gexpOf (t γ : ℝ) : ℕ := if h : Coupled t γ then Nat.find h else 780

theorem gexpOf_ge (t γ : ℝ) : 780 ≤ gexpOf t γ := by
  classical
  unfold gexpOf
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

theorem Coupled.eq {t γ : ℝ} (h : Coupled t γ) : |γ| = t^(gexpOf t γ + 20) := by
  classical
  unfold gexpOf
  split_ifs
  exact (Nat.find_spec h).2

theorem coupled_of_eq {t γ : ℝ} {M : ℕ} (hM : 780 ≤ M) (h : |γ| = t^(M+20)) : Coupled t γ :=
  ⟨M, hM, h⟩

/-- The manuscript's form with a natural exponent `B = N ≥ 40`: `|γ| = (t^20)^N`. -/
theorem coupled_of_nat {t γ : ℝ} {N : ℕ} (hN : 40 ≤ N) (h : |γ| = t^(20*N)) : Coupled t γ :=
  ⟨20*N-20, by omega, by rw [h]; congr 1; omega⟩

/-- The installed calibration `B = 40`. -/
theorem coupled_installed {t γ : ℝ} (h : |γ| = t^800) : Coupled t γ := ⟨780, le_rfl, h⟩

/-- The calibration `B = 52`. -/
theorem coupled_52 {t γ : ℝ} (h : |γ| = t^1040) : Coupled t γ := ⟨1020, by norm_num, h⟩

theorem coupled_pow (t : ℝ) {M : ℕ} (hM : 780 ≤ M) (ht : 0 ≤ t) : Coupled t (t^(M+20)) :=
  ⟨M, hM, abs_of_nonneg (pow_nonneg ht _)⟩

/-- For `0 < t < 1` the exponent is determined by the coupling. -/
theorem gexpOf_eq {t γ : ℝ} {M : ℕ} (ht : 0 < t) (ht1 : t < 1) (hM : 780 ≤ M)
    (h : |γ| = t^(M+20)) : gexpOf t γ = M := by
  have e := (coupled_of_eq hM h).eq
  rw [h] at e
  have := pow_right_injective₀ ht ht1.ne e
  omega

theorem Coupled.pos {t γ : ℝ} (h : Coupled t γ) (ht : 0 < t) : 0 < |γ| := by
  rw [h.eq]; exact pow_pos ht _

theorem Coupled.le_pow {t γ : ℝ} (h : Coupled t γ) (ht : 0 ≤ t) (ht1 : t ≤ 1) {k : ℕ}
    (hk : k ≤ 800) : |γ| ≤ t^k := by
  rw [h.eq]
  exact pow_le_pow_of_le_one ht ht1 (by have := gexpOf_ge t γ; omega)

/-- The manuscript's exponent `B = M/20+1` of the pair `(t, γ)`. -/
def couplingB (t γ : ℝ) : ℝ := (gexpOf t γ : ℝ)/20+1

theorem couplingB_ge (t γ : ℝ) : 40 ≤ couplingB t γ := by
  have h : (780:ℝ) ≤ (gexpOf t γ : ℝ) := by exact_mod_cast gexpOf_ge t γ
  unfold couplingB; linarith

theorem couplingB_installed {t γ : ℝ} (ht : 0 < t) (ht1 : t < 1) (h : |γ| = t^800) :
    couplingB t γ = 40 := by
  rw [couplingB, gexpOf_eq ht ht1 le_rfl h]; norm_num

theorem couplingB_52 {t γ : ℝ} (ht : 0 < t) (ht1 : t < 1) (h : |γ| = t^1040) :
    couplingB t γ = 52 := by
  rw [couplingB, gexpOf_eq ht ht1 (by norm_num) h]; norm_num

/-- The relation `|γ| = ε^B` at `ε = t^20`. -/
theorem Coupled.rpow {t γ : ℝ} (h : Coupled t γ) (ht : 0 ≤ t) :
    |γ| = (t^20) ^ couplingB t γ := by
  rw [h.eq, ← Real.rpow_natCast t 20, ← Real.rpow_mul ht, ← Real.rpow_natCast]
  congr 1
  unfold couplingB; push_cast; ring

theorem margin_coupled (t γ : ℝ) : crowdedMargin (couplingB t γ) (9/10) (1/4) :=
  margin_of_ge (couplingB_ge t γ)

/-- A concrete numerical family; the schedule beta is 9/10 and the norm margin is strict.
The exponent `B` is an argument; the installed value is 40. -/
def numbers (ε B : ℝ) : Numerics := ⟨ε, 1/4, 1/4, 1/4, 1/8, 1/8, B, 1, 1⟩

theorem numbers_admissible {ε γ B : ℝ} (hε : 0 < ε) (hle : ε ≤ 1/8) (hB : 40 ≤ B)
    (hγ : |γ| = ε ^ B) : (numbers ε B).Admissible γ := by
  constructor
  · exact ⟨hε, hle, hle⟩
  · norm_num [numbers]
  · norm_num [numbers]
  · change 1 < B; linarith
  · exact hγ
  · norm_num [numbers]

/-- One positive sample in the numerical family. -/
theorem sample_admissible : (numbers (1/8) 40).Admissible ((1/8 : ℝ) ^ (40 : ℕ)) := by
  apply numbers_admissible (by norm_num) (le_refl _) le_rfl
  rw [abs_of_pos (by positivity)]; exact (Real.rpow_natCast _ _).symm

theorem sample_positive : 0 < ((1/8 : ℝ) ^ (40 : ℕ)) := by positivity

/-- The numerical conditions have a choice for every smaller nonzero coupling, at every natural
exponent `N ≥ 40` (the installed statement is `N = 40`).
This only inhabits `Numerics.Admissible` and the crowded margin, not E1 or E2. -/
theorem all_smaller_couplings {N : ℕ} (hN : 40 ≤ N) {γ : ℝ} (hγ : 0 < |γ|)
    (hsmall : |γ| < ((1/8 : ℝ) ^ N)) :
    ∃ ε : ℝ, (numbers ε N).Admissible γ ∧ crowdedMargin (numbers ε N).B (9/10) (numbers ε N).κ := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let ε := |γ| ^ ((N:ℝ)⁻¹)
  have hε : 0 < ε := Real.rpow_pos_of_pos hγ _
  have hεpow : ε ^ (N : ℝ) = |γ| := by
    dsimp [ε]
    rw [← Real.rpow_mul hγ.le, inv_mul_cancel₀ hN0.ne', Real.rpow_one]
  have hle : ε ≤ 1/8 := by
    have h := Real.rpow_lt_rpow hγ.le hsmall (by positivity : (0 : ℝ) < (N:ℝ)⁻¹)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1/8),
      mul_inv_cancel₀ hN0.ne', Real.rpow_one] at h
    exact h.le
  exact ⟨ε, numbers_admissible hε hle (by exact_mod_cast hN) hεpow.symm,
    margin_of_ge (show (40:ℝ) ≤ (N:ℝ) by exact_mod_cast hN)⟩

/-- Choose the auxiliary reserve after the uniform inventory constant. -/
def reserve (D : ℝ) : ℝ := min (1/8) (1/(200*D))

theorem reserve_pos {D : ℝ} (hD : 0 < D) : 0 < reserve D := by
  unfold reserve
  positivity

theorem reserve_budget {D : ℝ} (hD : 0 < D) : D * reserve D ≤ 1/200 := by
  have h := min_le_right (1/8 : ℝ) (1/(200*D))
  have hp := mul_le_mul_of_nonneg_left h hD.le
  have heq : D * (1/(200*D)) = 1/200 := by field_simp
  exact hp.trans_eq heq

/-- For each finite positive inventory constant, a positive uniform coupling threshold
makes the actual rate `D * (|γ| / ε)` at most 1/200, at every natural exponent `N ≥ 40`. -/
theorem reserve_all_smaller {N : ℕ} (hN : 40 ≤ N) {D γ : ℝ} (hD : 0 < D) (hγ : 0 < |γ|)
    (hsmall : |γ| < (reserve D)^ N) :
    ∃ ε : ℝ, (numbers ε N).Admissible γ ∧ ε ≤ reserve D ∧
      D * ((numbers ε N).Γ γ) ≤ 1/200 ∧
      crowdedMargin (numbers ε N).B (9/10) (numbers ε N).κ := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let ε := |γ| ^ ((N:ℝ)⁻¹)
  have hε : 0 < ε := Real.rpow_pos_of_pos hγ _
  have hp : ε ^ (N : ℝ) = |γ| := by
    dsimp [ε]
    rw [← Real.rpow_mul hγ.le, inv_mul_cancel₀ hN0.ne', Real.rpow_one]
  have hle : ε ≤ reserve D := by
    have h := Real.rpow_lt_rpow hγ.le hsmall (by positivity : (0 : ℝ) < (N:ℝ)⁻¹)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (reserve_pos hD).le,
      mul_inv_cancel₀ hN0.ne', Real.rpow_one] at h
    exact h.le
  have h8 : ε ≤ 1/8 := hle.trans (min_le_left _ _)
  have h1 : ε ≤ 1 := by linarith
  have hΓ : (numbers ε N).Γ γ ≤ ε := by
    have hc : |γ| = ε ^ N := by simpa [Real.rpow_natCast] using hp.symm
    simp only [Numerics.Γ, numbers, hc]
    obtain ⟨m, rfl⟩ : ∃ m, N = m+2 := ⟨N-2, by omega⟩
    rw [pow_succ, mul_div_cancel_right₀ _ (ne_of_gt hε), pow_succ]
    exact mul_le_of_le_one_left hε.le (pow_le_one₀ hε.le h1)
  refine ⟨ε, numbers_admissible hε h8 (by exact_mod_cast hN) hp.symm, hle, ?_,
    margin_of_ge (show (40:ℝ) ≤ (N:ℝ) by exact_mod_cast hN)⟩
  exact (mul_le_mul_of_nonneg_left hΓ hD.le).trans
    ((mul_le_mul_of_nonneg_left hle hD.le).trans (reserve_budget hD))

/-- The same numerical choice with the auxiliary reserve actually installed in `Numerics`. -/
def reservedNumbers (D ε B : ℝ) : Numerics := { numbers ε B with δaux := reserve D }

theorem reserved_all_smaller {N : ℕ} (hN : 40 ≤ N) {D γ : ℝ} (hD : 0 < D) (hγ : 0 < |γ|)
    (hsmall : |γ| < (reserve D)^ N) :
    ∃ ε : ℝ, (reservedNumbers D ε N).Admissible γ ∧
      D * (reservedNumbers D ε N).Γ γ ≤ 1/200 ∧
      crowdedMargin (reservedNumbers D ε N).B (9/10) (reservedNumbers D ε N).κ := by
  obtain ⟨ε, hadm, hε, hrate, hmargin⟩ := reserve_all_smaller hN hD hγ hsmall
  refine ⟨ε, ?_, hrate, hmargin⟩
  exact ⟨⟨hadm.ε.1, hε, hadm.ε.2.2⟩, hadm.τ0, hadm.κ, hadm.B,
    hadm.coupling, hadm.consts⟩

end ImbrieModel.AEConstants
