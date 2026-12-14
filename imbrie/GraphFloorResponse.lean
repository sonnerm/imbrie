import Mathlib

/-! # Field response with a graded gap floor

A fixed choice of pass masks allows each accepted reciprocal to be extended
over the whole field fiber. The cubic interpolation matches both the value
and the first derivative of the reciprocal at the floor.
-/

noncomputable section
open Filter
open scoped Topology

namespace ImbrieModel.GraphFloorResponse

private def profile (x : ℝ) := if x^2 ≤ 1 then 2*x - x^3 else x⁻¹
private def slope (x : ℝ) := if x^2 ≤ 1 then 2 - 3*x^2 else -(x^2)⁻¹

private theorem profile_eq_inv {x : ℝ} (h : 1 ≤ x^2) : profile x = x⁻¹ := by
  unfold profile
  split_ifs with hin
  · have hx : x = 1 ∨ x = -1 := by
      have := le_antisymm hin h
      exact sq_eq_one_iff.mp this
    rcases hx with rfl | rfl <;> norm_num
  · rfl

private theorem profile_hasDerivAt (x : ℝ) : HasDerivAt profile (slope x) x := by
  have poly : HasDerivAt (fun y : ℝ => 2*y - y^3) (2 - 3*x^2) x := by
    convert (((hasDerivAt_id x).const_mul 2).sub ((hasDerivAt_id x).pow 3)) using 1 <;> first | rfl | simp
  by_cases hin : x^2 < 1
  · rw [slope, ite_eq_left hin.le]
    apply poly.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds hin] with y hy
    exact ite_eq_left (le_of_lt hy)
  have hout : 1 ≤ x^2 := le_of_not_gt hin
  have hx : x ≠ 0 := by intro hz; subst x; norm_num at hout
  have invD : HasDerivAt (fun y : ℝ => y⁻¹) (-(x^2)⁻¹) x := by
    simpa [Pi.inv_def, div_eq_mul_inv] using (hasDerivAt_id x).inv hx
  by_cases he : x^2 = 1
  · rw [slope, ite_eq_left he.le]
    have matchD : -(x^2)⁻¹ = 2 - 3*x^2 := by rw [he]; norm_num
    rw [matchD] at invD
    have hi : HasDerivWithinAt profile (2 - 3*x^2) {y : ℝ | y^2 ≤ 1} x :=
      poly.hasDerivWithinAt.congr_of_mem (fun _ hy => ite_eq_left hy) he.le
    have ho : HasDerivWithinAt profile (2 - 3*x^2) {y : ℝ | 1 ≤ y^2} x :=
      invD.hasDerivWithinAt.congr_of_mem (fun _ hy => profile_eq_inv hy) he.ge
    have cover : {y : ℝ | y^2 ≤ 1} ∪ {y : ℝ | 1 ≤ y^2} = Set.univ :=
      Set.eq_univ_of_forall fun y => le_total (y^2) 1
    simpa only [cover, hasDerivWithinAt_univ] using hi.union ho
  · have hgt := lt_of_le_of_ne hout (Ne.symm he)
    rw [slope, ite_eq_right (not_le_of_gt hgt)]
    apply invD.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const (continuous_id.pow 2)).mem_nhds hgt] with y hy
    exact profile_eq_inv (le_of_lt hy)

private theorem profile_smooth : ContDiff ℝ 1 profile := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (profile_hasDerivAt x).differentiableAt, ?_⟩
  rw [show deriv profile = slope from funext fun x => (profile_hasDerivAt x).deriv]
  apply continuous_if_le (continuous_id.pow 2) continuous_const (by fun_prop)
  · apply ContinuousOn.neg
    exact (continuous_id.pow 2).continuousOn.inv₀ fun x hx => by
      change 1 ≤ x^2 at hx
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one hx)
  · intro x hx
    change x^2 = 1 at hx
    norm_num [hx]

private theorem profile_bounds (x : ℝ) : |profile x| ≤ 2 ∧ |slope x| ≤ 2 := by
  by_cases h : x^2 ≤ 1
  · rw [profile, slope, ite_eq_left h, ite_eq_left h]
    have hx : |x| ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
    rw [show 2*x-x^3 = x*(2-x^2) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2-x^2)]
    exact ⟨(mul_le_mul_of_nonneg_right hx (by linarith)).trans (by nlinarith [sq_nonneg x]),
      abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg x]⟩⟩
  · have hx : 1 ≤ |x| := by nlinarith [sq_abs x, abs_nonneg x]
    rw [profile, slope, ite_eq_right h, ite_eq_right h, abs_inv, abs_neg, abs_inv,
      abs_of_nonneg (sq_nonneg x)]
    exact ⟨(inv_le_one_of_one_le₀ hx).trans (by norm_num),
      (inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge h))).trans (by norm_num)⟩

/-- Reciprocal used on the global extension of a passing branch with floor r. -/
def floorInv (r x : ℝ) := profile (x/r) / r

theorem floorInv_eq {r x : ℝ} (hr : 0 < r) (hx : r ≤ |x|) : floorInv r x = x⁻¹ := by
  have h : 1 ≤ |x/r| := by rwa [abs_div, abs_of_pos hr, le_div_iff₀ hr, one_mul]
  rw [floorInv, profile_eq_inv (by nlinarith [sq_abs (x/r)] : 1 ≤ (x/r)^2)]
  simp [div_eq_mul_inv, mul_right_comm r, hr.ne']

theorem floorInv_smooth (r : ℝ) : ContDiff ℝ 1 (floorInv r) :=
  (profile_smooth.comp (contDiff_id.div_const r)).div_const r

private theorem floorInv_deriv_eq (r x : ℝ) : deriv (floorInv r) x = slope (x/r) / r^2 := by
  have hd := ((profile_hasDerivAt (x/r)).comp x ((hasDerivAt_id x).div_const r)).div_const r
  have hd_deriv : deriv (floorInv r) x = slope (x/r) * (1/r) / r := hd.deriv
  exact hd_deriv.trans (by ring)

theorem floorInv_bounds {r : ℝ} (hr : 0 < r) (x : ℝ) :
    |floorInv r x| ≤ 2/r ∧ |deriv (floorInv r) x| ≤ 2/r^2 := by
  rw [floorInv_deriv_eq, floorInv, abs_div, abs_of_pos hr, abs_div, abs_of_pos (sq_pos_of_pos hr)]
  exact ⟨div_le_div_of_nonneg_right (profile_bounds _).1 hr.le,
    div_le_div_of_nonneg_right (profile_bounds _).2 (sq_nonneg r)⟩

/-- Product rule for a common bound on the slopes of the installed gaps.
Repeated denominators may have distinct indices. -/
theorem word_deriv_le_of_slope {ι : Type*} [DecidableEq ι] (edges : Finset ι)
    (D : ι → ℝ → ℝ) (x a : ℝ) {r L : ℝ} (hr : 0 < r)
    (hd : ∀ i ∈ edges, DifferentiableAt ℝ (D i) x)
    (hs : ∀ i ∈ edges, |deriv (D i) x| ≤ L) :
    |deriv (fun t => a * ∏ i ∈ edges, floorInv r (D i t)) x| ≤
      |a| * (edges.card * ((2/r)^(edges.card-1) * (2*L/r^2))) := by
  let f (i : ι) (t : ℝ) := floorInv r (D i t)
  have smooth := (floorInv_smooth r).differentiable (by norm_num)
  have factor (i : ι) (hi : i ∈ edges) : DifferentiableAt ℝ (f i) x :=
    smooth.differentiableAt.comp x (hd i hi)
  have slopeBound (i : ι) (hi : i ∈ edges) : |deriv (f i) x| ≤ 2*L/r^2 := by
    have chain := (smooth (D i x)).hasDerivAt.comp x (hd i hi).hasDerivAt
    change |deriv (floorInv r ∘ D i) x| ≤ _
    rw [chain.deriv, abs_mul]
    calc
      _ ≤ (2/r^2)*L := mul_le_mul (floorInv_bounds hr _).2 (hs i hi) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  change |deriv (fun t => a * ∏ i ∈ edges, f i t) x| ≤ _
  rw [deriv_const_mul_field, deriv_fun_finsetProd factor, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg a)
  calc
    _ ≤ ∑ i ∈ edges, |(∏ j ∈ edges.erase i, f j x) * deriv (f i) x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ edges, (2/r)^(edges.card-1) * (2*L/r^2) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, Finset.abs_prod]
      apply mul_le_mul _ (slopeBound i hi) (abs_nonneg _) (by positivity)
      calc
        _ ≤ ∏ _j ∈ edges.erase i, 2/r :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => (floorInv_bounds hr (D j x)).1)
        _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem hi]
    _ = _ := by simp

/-- Bare gaps have coordinate slope at most two. -/
theorem word_deriv_le {ι : Type*} [DecidableEq ι] (edges : Finset ι)
    (D : ι → ℝ → ℝ) (x a : ℝ) {r : ℝ} (hr : 0 < r)
    (hd : ∀ i ∈ edges, DifferentiableAt ℝ (D i) x)
    (hs : ∀ i ∈ edges, |deriv (D i) x| ≤ 2) :
    |deriv (fun t => a * ∏ i ∈ edges, floorInv r (D i t)) x| ≤
      |a| * (edges.card * ((2/r)^(edges.card-1) * (4/r^2))) := by
  simpa only [show (2:ℝ)*2=4 by norm_num] using word_deriv_le_of_slope edges D x a hr hd hs

/-- Uniform word bound for the diagonal orders installed after the third
rotation. The first two rotations use generator orders at most three. -/
theorem step_three_word_response {ι : Type*} [DecidableEq ι] (edges : Finset ι)
    (D : ι → ℝ → ℝ) (x a w ε : ℝ) (n : ℕ) (band : n = 4 ∨ n = 6)
    (count : edges.card < n) (he : 0 < ε) (small : ε ≤ 1)
    (amp : |a| ≤ w * (ε^20)^n)
    (hd : ∀ i ∈ edges, DifferentiableAt ℝ (D i) x)
    (hs : ∀ i ∈ edges, |deriv (D i) x| ≤ 2) :
    |deriv (fun t => a * ∏ i ∈ edges, floorInv (ε^3) (D i t)) x| ≤
      320 * w * ε^(17*n) := by
  have hr : 0 < ε^3 := by positivity
  have hbase : 1 ≤ 2 / ε^3 := by
    rw [le_div_iff₀ hr]
    have : ε^3 ≤ 1 := pow_le_one₀ he.le small
    linarith
  have hn : edges.card - 1 ≤ n - 2 := by omega
  have hm : (edges.card : ℝ) ≤ 5 := by exact_mod_cast (by omega : edges.card ≤ 5)
  have hw : 0 ≤ w := nonneg_of_mul_nonneg_left ((abs_nonneg a).trans amp) (by positivity)
  calc
    _ ≤ _ := word_deriv_le edges D x a hr hd hs
    _ ≤ (w * (ε^20)^n) * (5 * ((2/ε^3)^(n-2) * (4/(ε^3)^2))) := by
      gcongr
    _ ≤ _ := by
      rcases band with rfl | rfl <;> norm_num <;> field_simp <;>
        nlinarith [mul_nonneg hw (pow_nonneg he.le 80)]

/-- Smooth saturation of a real generator entry at its amplitude threshold.
The cubic terms of the two profiles cancel throughout the passing interval. -/
def cap (s x : ℝ) := s * (8 * profile (x/s/2) - profile (x/s))/6

theorem cap_eq {s x : ℝ} (hs : 0 < s) (hx : |x| ≤ s) : cap s x = x := by
  have h : |x/s| ≤ 1 := by rwa [abs_div, abs_of_pos hs, div_le_one hs]
  have h₁ : (x/s)^2 ≤ 1 := by nlinarith [sq_abs (x/s), abs_nonneg (x/s)]
  have h₂ : (x/s/2)^2 ≤ 1 := by nlinarith
  rw [cap, profile, ite_eq_left h₂, profile, ite_eq_left h₁]
  field_simp
  ring

theorem cap_smooth (s : ℝ) : ContDiff ℝ 1 (cap s) := by
  have h₁ : ContDiff ℝ 1 (fun x : ℝ => profile (x/s)) := profile_smooth.comp (contDiff_id.div_const s)
  have h₂ : ContDiff ℝ 1 (fun x : ℝ => profile (x/s/2)) :=
    profile_smooth.comp ((contDiff_id.div_const s).div_const 2)
  unfold cap
  fun_prop

private theorem cap_deriv_eq {s : ℝ} (hs : 0 < s) (x : ℝ) :
    deriv (cap s) x = (4*slope (x/s/2)-slope (x/s))/6 := by
  let u := x/s
  have h₁ := profile_hasDerivAt u
  have h₂ := profile_hasDerivAt (u/2)
  have hu := (hasDerivAt_id x).div_const s
  have hD := ((((h₂.comp x (hu.div_const 2)).const_mul 8).sub
    (h₁.comp x hu)).const_mul s).div_const 6
  have d : deriv (cap s) x = s*(8*(slope (u/2)*(1/s/2))-slope u*(1/s))/6 := hD.deriv
  rw [d]
  change s*(8*(slope (u/2)*(1/s/2))-slope u*(1/s))/6 = (4*slope (u/2)-slope u)/6
  field_simp
  ring

/-- Value and slope at the center of the smooth reciprocal extension. -/
theorem floorInv_at_zero (r : ℝ) : floorInv r 0 = 0 ∧ HasDerivAt (floorInv r) (2/r^2) 0 := by
  constructor
  · simp [floorInv, profile]
  · have h := ((floorInv_smooth r).differentiable (by norm_num) 0).hasDerivAt
    simpa [floorInv_deriv_eq, slope] using h

theorem cap_bounds {s : ℝ} (hs : 0 < s) (x : ℝ) :
    |cap s x| ≤ 3*s ∧ |deriv (cap s) x| ≤ 2 := by
  let u := x/s
  have derivEq := cap_deriv_eq hs x
  have hp := abs_le.mp (profile_bounds u).1
  have hq := abs_le.mp (profile_bounds (u/2)).1
  have hd := abs_le.mp (profile_bounds u).2
  have he := abs_le.mp (profile_bounds (u/2)).2
  change |s*(8*profile (u/2)-profile u)/6| ≤ _ ∧ _
  rw [derivEq, abs_div, abs_mul, abs_of_pos hs, abs_of_pos (by norm_num : (0:ℝ)<6)]
  constructor
  · have h : |8*profile (u/2)-profile u| ≤ 18 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [mul_le_mul_of_nonneg_left h hs.le]
  · exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem slope_lipschitz (x y : ℝ) : |slope x - slope y| ≤ 8*|x-y| := by
  let lo (t : ℝ) := min |t| 1
  let hi (t : ℝ) := max |t| 1
  have formula (t : ℝ) : slope t = 3 - 3*(lo t)^2 - (hi t)⁻¹^2 := by
    by_cases h : |t| ≤ 1
    · have ht : t^2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
      simp [slope, ht, lo, hi, min_eq_left h, max_eq_right h, sq_abs]; ring
    · have ht : ¬ t^2 ≤ 1 := by nlinarith [sq_abs t, lt_of_not_ge h]
      simp [slope, ht, lo, hi, min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h),
        ← abs_inv, sq_abs]
  have dlo : |lo x - lo y| ≤ |x-y| := by
    refine le_trans ?_ (abs_abs_sub_abs_le_abs_sub x y)
    simpa [lo] using abs_min_sub_min_le_max |x| (1:ℝ) |y| 1
  have dhi : |hi x - hi y| ≤ |x-y| :=
    (abs_max_sub_max_le_abs _ _ _).trans (abs_abs_sub_abs_le_abs_sub x y)
  have hge (t : ℝ) : 1 ≤ hi t := le_max_right ..
  have hpos (t : ℝ) : 0 < hi t := zero_lt_one.trans_le (hge t)
  have hinv (t : ℝ) : (hi t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hge t)
  have diff : |(hi x)⁻¹ - (hi y)⁻¹| ≤ |x-y| := by
    have eq : (hi x)⁻¹ - (hi y)⁻¹ = (hi y-hi x) * (hi x)⁻¹ * (hi y)⁻¹ := by
      field_simp [(hpos x).ne', (hpos y).ne']
    rw [eq, abs_mul, abs_mul, abs_sub_comm (hi y), abs_of_pos (inv_pos.mpr (hpos x)),
      abs_of_pos (inv_pos.mpr (hpos y))]
    calc
      _ ≤ |x-y| * 1 * 1 := by gcongr <;> apply hinv
      _ = _ := by ring
  have sqDiff {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
      |a^2-b^2| ≤ 2*|a-b| := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg a0 b0)]
    nlinarith [mul_le_mul_of_nonneg_right (show a+b ≤ 2 by linarith) (abs_nonneg (a-b))]
  have h₁ := sqDiff (le_min (abs_nonneg x) zero_le_one) (min_le_right |x| 1)
    (le_min (abs_nonneg y) zero_le_one) (min_le_right |y| 1)
  have h₂ := sqDiff (inv_pos.mpr (hpos x)).le (hinv x) (inv_pos.mpr (hpos y)).le (hinv y)
  rw [formula x, formula y, show 3-3*lo x^2-(hi x)⁻¹^2-(3-3*lo y^2-(hi y)⁻¹^2) =
    -(3*(lo x^2-lo y^2)) - ((hi x)⁻¹^2-(hi y)⁻¹^2) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3)]
  change |lo x ^ 2 - lo y ^ 2| ≤ 2 * |lo x - lo y| at h₁
  linarith

/-- Uniform change of the reciprocal derivative across a spectator flip,
including points on opposite sides of the physical floor. -/
theorem floorInv_deriv_sub {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    |deriv (floorInv r) x - deriv (floorInv r) y| ≤ (8/r^3)*|x-y| := by
  rw [floorInv_deriv_eq, floorInv_deriv_eq, ← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hr)]
  have h := slope_lipschitz (x/r) (y/r)
  rw [← sub_div, abs_div, abs_of_pos hr] at h
  exact (div_le_div_of_nonneg_right h (sq_nonneg r)).trans_eq (by ring)

/-- Uniform change of the amplitude cap derivative on the full fiber. -/
theorem cap_deriv_sub {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    |deriv (cap s) x - deriv (cap s) y| ≤ (4/s)*|x-y| := by
  rw [cap_deriv_eq hs, cap_deriv_eq hs, ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<6)]
  have h₁ := slope_lipschitz (x/s/2) (y/s/2)
  have h₂ := slope_lipschitz (x/s) (y/s)
  rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos hs, abs_of_pos (by norm_num : (0:ℝ)<2)] at h₁
  rw [← sub_div, abs_div, abs_of_pos hs] at h₂
  rw [show 4*slope (x/s/2)-slope (x/s)-(4*slope (y/s/2)-slope (y/s)) =
    4*(slope (x/s/2)-slope (y/s/2))-(slope (x/s)-slope (y/s)) by ring]
  have tri := abs_sub (4*(slope (x/s/2)-slope (y/s/2))) (slope (x/s)-slope (y/s))
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)] at tri
  linarith only [tri, h₁, h₂, show (4/s)*|x-y| = 4*(|x-y|/s) by ring]

end ImbrieModel.GraphFloorResponse
