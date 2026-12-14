import imbrie.ScaleWindow

/-! # Graded prices for finite menus of clear ratio tests -/

open MBL MeasureTheory
open scoped ENNReal

noncomputable section
namespace ImbrieModel.Multiscale

/-- The spin pair, its flipped pivot and the center are prescribed before
sampling the disorder. The tested matrix element may depend on the sample. -/
structure ClearRatioTest (L : ℕ) where
  degree : ℕ
  left : Config L
  right : Config L
  pivot : Fin L
  flipped : left pivot ≠ right pivot
  center : ℝ
  numerator : Disorder → ℂ

variable {P : DisorderLaw} {γ t : ℝ} {p : Prices t} {L k : ℕ}

/-- At zero center this is the installed-energy ratio test of the scale
step, restricted to a clear pivot. -/
def ClearRatioTest.failure {o : ℤ} (test : ClearRatioTest L)
    (scale : ScaleClass P γ t p o L k) (threshold : ℝ) : Set Disorder :=
  {ω | Clear (scale.paid ω) test.pivot ∧
    Real.exp (-threshold*t*test.degree) *
      |scale.energy ω test.left - scale.energy ω test.right - test.center| < ‖test.numerator ω‖}

theorem ScaleClass.law_clear_ratio_test_le {o : ℤ} (scale : ScaleClass P γ t p o L k)
    (test : ClearRatioTest L) (a b : ℝ)
    (clear : MeasurableSet {ω | Clear (scale.paid ω) test.pivot})
    (amplitude : ∀ᵐ ω ∂law P, ‖test.numerator ω‖ ≤ Real.exp (-a*t*test.degree)) :
    law P (test.failure scale b) ≤
      (2 * (P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (Real.exp (-(a-b)*t*test.degree)) := by
  let δ := Real.exp (-(a-b)*t*test.degree)
  refine (measure_mono_ae ?_).trans
    (scale.law_clear_gap_window_le test.left test.right test.pivot test.flipped clear test.center δ)
  filter_upwards [amplitude] with ω amp h
  refine ⟨h.1, ?_⟩
  have raw : Real.exp (-b*t*test.degree) *
      |scale.energy ω test.left - scale.energy ω test.right - test.center| <
        Real.exp (-a*t*test.degree) := h.2.trans_le amp
  have window : |scale.energy ω test.left - scale.energy ω test.right - test.center| <
      Real.exp (-a*t*test.degree) / Real.exp (-b*t*test.degree) := by
    apply (lt_div_iff₀ (Real.exp_pos _)).mpr
    rwa [mul_comm]
  refine window.trans_eq ?_
  dsimp [δ]
  rw [← Real.exp_sub]
  congr 1
  ring

/-- For one prescribed window, each pair of configurations on that window
contributes at most one label. A separate count can account for support choices
or other graph labels before applying the graded menu bound. -/
theorem card_local_pair_menu_le {ι : Type*} (menu : Finset ι) (W : Finset (Fin L))
    (pattern : ι → ((W → Fin 2) × (W → Fin 2)))
    (distinct : Set.InjOn pattern (menu : Set ι)) : menu.card ≤ 4^W.card := by
  classical
  calc
    _ = (menu.image pattern).card := (Finset.card_image_of_injOn distinct).symm
    _ ≤ Fintype.card ((W → Fin 2) × (W → Fin 2)) := Finset.card_le_univ _
    _ = _ := by simp [Fintype.card_prod, ← mul_pow]

theorem card_local_pair_menu_exp_le {ι : Type*} (menu : Finset ι) (W : Finset (Fin L))
    (pattern : ι → ((W → Fin 2) × (W → Fin 2)))
    (distinct : Set.InjOn pattern (menu : Set ι)) {width : ℝ} (size : (W.card : ℝ) ≤ width) :
    (menu.card : ℝ) ≤ Real.exp (Real.log 4 * width) := by
  have hs : (menu.card : ℝ) ≤ (4 : ℝ)^W.card := by
    exact_mod_cast card_local_pair_menu_le menu W pattern distinct
  have eq : (4 : ℝ)^W.card = Real.exp (Real.log 4 * W.card) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  exact (hs.trans_eq eq).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left size (Real.log_nonneg (by norm_num))))

/-- Price the clear failures in a finite menu associated with one anchor.
The degree-dependent numerator budget pays the exponential label count
with the remaining exponent `(a-b)t-labelRate`. -/
theorem ScaleClass.law_clear_ratio_menu_graded_le {o : ℤ} (scale : ScaleClass P γ t p o L k)
    {ι : Type*} (menu : Finset ι) (test : ι → ClearRatioTest L) (d : ℕ)
    (a b labelRate C : ℝ) (hC : 0 ≤ C) (leftover : 0 < (a-b)*t-labelRate)
    (count : ∀ n, ((menu.filter fun h => (test h).degree = n).card : ℝ) ≤ C * Real.exp (labelRate*n))
    (clear : ∀ h ∈ menu, MeasurableSet {ω | Clear (scale.paid ω) (test h).pivot})
    (amplitude : ∀ h ∈ menu,
      ∀ᵐ ω ∂law P, ‖(test h).numerator ω‖ ≤ Real.exp (-a*t*(test h).degree)) :
    law P {ω | ∃ h ∈ menu, d ≤ (test h).degree ∧ ω ∈ (test h).failure scale b}
      ≤ ENNReal.ofReal
        (2*(P.densityBound : ℝ)*C/(1-Real.exp (-((a-b)*t-labelRate))) *
          Real.exp (-((a-b)*t-labelRate)*d)) := by
  classical
  let c := (a-b)*t-labelRate
  let A := 2*(P.densityBound : ℝ)*C
  let E (n : ℕ) :=
    ⋃ h ∈ menu.filter (fun h => (test h).degree = n), (test h).failure scale b
  have cover : {ω | ∃ h ∈ menu, d ≤ (test h).degree ∧ ω ∈ (test h).failure scale b}
      ⊆ ⋃ j, E (d+j) := by
    rintro ω ⟨h, mh, hd, fail⟩
    refine Set.mem_iUnion.mpr ⟨(test h).degree-d, Set.mem_iUnion₂.mpr ⟨h, ?_, fail⟩⟩
    exact Finset.mem_filter.mpr ⟨mh, by omega⟩
  have per (n : ℕ) : law P (E n) ≤ ENNReal.ofReal (A*Real.exp (-c*n)) := by
    let S := menu.filter (fun h => (test h).degree = n)
    let z := ENNReal.ofReal (Real.exp (-(a-b)*t*n))
    change law P (⋃ h ∈ S, (test h).failure scale b) ≤ _
    refine (measure_biUnion_finset_le ..).trans ?_
    calc
      _ ≤ ∑ _h ∈ S, (2 * (P.densityBound : ℝ≥0∞))*z := by
        refine Finset.sum_le_sum fun h hh => ?_
        obtain ⟨mem, deg⟩ := Finset.mem_filter.mp hh
        simpa [z, deg] using scale.law_clear_ratio_test_le (test h) a b
          (clear h mem) (amplitude h mem)
      _ = ENNReal.ofReal ((S.card : ℝ)*(2*(P.densityBound : ℝ))*Real.exp (-(a-b)*t*n)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
        simp [z, mul_assoc, ENNReal.ofReal_coe_nnreal]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (count n) (by positivity)) (Real.exp_pos _).le).trans_eq ?_
        dsimp [A, c]
        calc
          _ = 2*(P.densityBound : ℝ)*C*
              (Real.exp (labelRate*n)*Real.exp (-(a-b)*t*n)) := by ring
          _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have qpos : 0 < Real.exp (-c) := Real.exp_pos _
  have qsmall : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr leftover)
  have series : HasSum (fun j : ℕ => A*Real.exp (-c*((d+j : ℕ):ℝ)))
      (A*Real.exp (-c*d)/(1-Real.exp (-c))) := by
    have geo := (hasSum_geometric_of_lt_one qpos.le qsmall).mul_left (A*Real.exp (-c*d))
    convert geo using 1
    · ext j
      have e : Real.exp (-c*((d+j : ℕ):ℝ)) =
          Real.exp (-c*d) * Real.exp (-c)^j := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      change A * Real.exp (-c*((d+j : ℕ):ℝ)) =
        (A * Real.exp (-c*d)) * Real.exp (-c)^j
      rw [e]
      dsimp [A]
      ring
    · rw [div_eq_mul_inv]
  refine (measure_mono cover).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum fun j => per (d+j)).trans_eq ?_))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by dsimp [A]; positivity) series.summable,
    series.tsum_eq]
  congr 1
  dsimp [A, c]
  ring

/-- A concrete rejection event can use the graded clear estimate through an
almost-sure covering by the menu. This is a structural requirement on the
proposal: every rejected label touching the anchor must exhibit a listed
fixed-pair failure with a clear pivot. Rejections with no such pivot need an
additional exceptional-event bound. -/
theorem ScaleClass.law_rejections_le_of_clear_menu {o : ℤ} (scale : ScaleClass P γ t p o L k)
    {ι : Type*} (menu : Finset ι) (test : ι → ClearRatioTest L) (d : ℕ)
    (a b labelRate C : ℝ) (hC : 0 ≤ C) (leftover : 0 < (a-b)*t-labelRate)
    (count : ∀ n, ((menu.filter fun h => (test h).degree = n).card : ℝ) ≤ C * Real.exp (labelRate*n))
    (clear : ∀ h ∈ menu, MeasurableSet {ω | Clear (scale.paid ω) (test h).pivot})
    (amplitude : ∀ h ∈ menu,
      ∀ᵐ ω ∂law P, ‖(test h).numerator ω‖ ≤ Real.exp (-a*t*(test h).degree))
    (rejected : Set Disorder)
    (cover : rejected ≤ᵐ[law P]
      {ω | ∃ h ∈ menu, d ≤ (test h).degree ∧ ω ∈ (test h).failure scale b}) :
    law P rejected ≤ ENNReal.ofReal
      (2*(P.densityBound : ℝ)*C/(1-Real.exp (-((a-b)*t-labelRate))) *
        Real.exp (-((a-b)*t-labelRate)*d)) :=
  (measure_mono_ae cover).trans
    (scale.law_clear_ratio_menu_graded_le menu test d a b labelRate C hC leftover count clear amplitude)

/-- The numerical conditions matching the clear-menu bound to the target
shape of `ScaleStep.failure_price`. If some failures have no clear pivot,
their separate bound must also fit the target prefactor. -/
theorem clear_menu_price_le_step_price (P : DisorderLaw) (p : Prices t)
    (a b labelRate C : ℝ) (d : ℕ)
    (rate : p.hullRate*t ≤ (a-b)*t-labelRate)
    (leftover : 0 < (a-b)*t-labelRate) (hC : 0 ≤ C)
    (factor : 2*(P.densityBound : ℝ)*C/(1-Real.exp (-((a-b)*t-labelRate))) ≤ p.hullFactor) :
    ENNReal.ofReal (2*(P.densityBound : ℝ)*C/(1-Real.exp (-((a-b)*t-labelRate))) *
      Real.exp (-((a-b)*t-labelRate)*d)) ≤
      ENNReal.ofReal (p.hullFactor * Real.exp (-p.hullRate*t*d)) := by
  have hq : Real.exp (-((a-b)*t-labelRate)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr leftover)
  have pos : 0 ≤ 2*(P.densityBound : ℝ)*C/(1-Real.exp (-((a-b)*t-labelRate))) := by
    exact div_nonneg (by positivity) (sub_nonneg.mpr hq.le)
  have expRate : Real.exp (-((a-b)*t-labelRate)*d) ≤ Real.exp (-p.hullRate*t*d) := by
    apply Real.exp_le_exp.mpr
    have fee := mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg (α := ℝ) d)
    linarith only [fee]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul factor expRate (Real.exp_pos _).le (pos.trans factor))

end ImbrieModel.Multiscale
