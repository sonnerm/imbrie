import imbrie.AESectors
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Real scalar bounds for the confluent kernels used by the actual endpoint roster. -/
noncomputable section
open MBL MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.AE.Kernel
open RecordStage

theorem profile_bound (χ : Birth.Stage.Cutoff) (hχ : ∀ t, |χ.χ t| ≤ 1) {δ : ℝ}
    (hd : 0 < δ) (x : ℝ) : |χ.fδ δ x| ≤ 1/δ := by
  by_cases hx : |x| ≤ δ
  · have h : |x/δ| ≤ 1 := by rwa [abs_div,abs_of_pos hd,div_le_one hd]
    simp only [Birth.Stage.Cutoff.fδ,χ.zero _ h,zero_div,abs_zero]
    positivity
  · have h : 0 < |x| := hd.trans (lt_of_not_ge hx)
    rw [Birth.Stage.Cutoff.fδ,abs_div,div_le_div_iff₀ h hd]
    exact (mul_le_mul_of_nonneg_right (hχ _) hd.le).trans (by linarith)

theorem first_integral (f : ℝ → ℝ) (hd : Differentiable ℝ f) (hc : Continuous (deriv f))
    (x y : ℝ) : first f x y = ∫ t in (0:ℝ)..1, deriv f (y+t*(x-y)) := by
  by_cases he : x = y
  · subst x; simp [first]
  have hh (t : ℝ) : HasDerivAt (fun s : ℝ => f (y+s*(x-y)))
      (deriv f (y+t*(x-y)) * (x-y)) t := by
    exact (hd _).hasDerivAt.comp t (by simpa using
      (((hasDerivAt_id t).mul_const (x-y)).const_add y))
  have cont : Continuous (fun t : ℝ => deriv f (y+t*(x-y))) :=
    hc.comp (by fun_prop)
  have hr := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun x _ => hh x) ((cont.mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const] at hr
  simp only [one_mul,zero_mul,add_zero,add_sub_cancel] at hr
  simp only [first,he,↓reduceIte,div_eq_iff (sub_ne_zero.mpr he)]
  linarith

theorem first_bound (f : ℝ → ℝ) (hd : Differentiable ℝ f) (hc : Continuous (deriv f))
    (B : ℝ) (hb : ∀ x, |deriv f x| ≤ B) (x y : ℝ) : |first f x y| ≤ B := by
  rw [first_integral f hd hc]
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (fun t _ => show ‖deriv f (y+t*(x-y))‖ ≤ B from hb _) :
      ‖∫ t in (0:ℝ)..1, deriv f (y+t*(x-y))‖ ≤ B * |1-0|)

theorem first_change (f : ℝ → ℝ) (hd : Differentiable ℝ f) (hc : Continuous (deriv f))
    {B : ℝ} (hb : 0 ≤ B) (hl : ∀ a b, |deriv f a-deriv f b| ≤ B*|a-b|)
    (x y z : ℝ) : |first f x y-first f z y| ≤ B*|x-z| := by
  rw [first_integral f hd hc x y,first_integral f hd hc z y,← intervalIntegral.integral_sub]
  · have h (t : ℝ) (ht : t ∈ Set.uIoc (0:ℝ) 1) :
        ‖deriv f (y+t*(x-y))-deriv f (y+t*(z-y))‖ ≤ B*|x-z| := by
      rw [Set.uIoc_of_le zero_le_one] at ht
      apply (hl _ _).trans
      rw [show y+t*(x-y)-(y+t*(z-y)) = t*(x-z) by ring,abs_mul,abs_of_nonneg ht.1.le]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) ht.2) hb
    simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const h
  all_goals exact (hc.comp (by fun_prop)).intervalIntegrable _ _

theorem second_bound (f : ℝ → ℝ) (hd : Differentiable ℝ f) (hc : Continuous (deriv f))
    (hdd : Differentiable ℝ (deriv f)) {B : ℝ} (hb : 0 ≤ B)
    (hB : ∀ a, |deriv (deriv f) a| ≤ B) (x y z : ℝ) : |second f x y z| ≤ B := by
  have hl (a b : ℝ) : |deriv f a-deriv f b| ≤ B*|a-b| :=
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hdd t) (fun t _ => hB t) (Set.mem_univ b) (Set.mem_univ a)
  unfold second
  split
  · split
    next eq =>
      exact (by rw [abs_div]; norm_num; linarith [hB x] : |deriv (deriv f) x / 2| ≤ B)
    next ne =>
      rw [abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))]
      have h := first_change f hd hc hb hl x x y
      rw [first_symm f y x] at h
      simpa [first,ne] using h
  · next ne =>
      rw [abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))]
      exact first_change f hd hc hb hl x y z

/-- The base cell's regularized inverse costs one inverse power of its actual cutoff. -/
theorem base (p : Principal L) (u : Disorder) (l r : ℕ) (a : Config L)
    (h : Sectors.Sector a (p.O.expr u)) (hd : 0 < p.δ u) (hc : ∀ t, |p.χ.χ t| ≤ 1) :
    ‖(p.triad l r .base).expr u‖ ≤ (1/p.δ u)*‖p.O.expr u‖ := by
  apply (Sectors.norm_skewPart _).trans
  exact Sectors.norm_raw p u l r .base a h _ (by positivity) (fun _ => profile_bound p.χ hc hd _)

end ImbrieModel.AE.Kernel

