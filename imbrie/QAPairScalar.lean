import imbrie.QUJetCalc

/-! # Difference estimates with positive endpoint cutoffs
Interpolate the cutoff and gap, so the samples need no connecting path in the hard region. -/

set_option autoImplicit false
noncomputable section
open scoped Classical

open ImbrieModel.Birth.Stage (Cutoff)
namespace QAPair

variable {χ : Cutoff} {a b x y v m : ℝ}

def interp (x y t : ℝ) := x + t * (y - x)

theorem step (x y t : ℝ) : HasDerivAt (interp x y) (y-x) t := by
  have h := (((hasDerivAt_id' t).mul_const (y-x)).const_add x)
  rw [one_mul] at h
  exact h

theorem inv_diff (hc : ∀ t, |χ.χ t| ≤ 1) (hd : ∀ t, |deriv χ.χ t| ≤ 24)
    (hl : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hab : |b-a| ≤ v) (hxy : |y-x| ≤ 2*v) :
    |χ.fδ b y - χ.fδ a x| ≤ 74 * v / m ^ 2 := by
  let F := fun t => χ.fδ (interp a b t) (interp x y t)
  have hp (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : m ≤ interp a b t := by
    unfold interp
    nlinarith [ht.1, ht.2]
  have H (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      DifferentiableAt ℝ F t ∧ ‖deriv F t‖ ≤ 74 * v / m ^ 2 := by
    obtain ⟨d,hd',hb'⟩ := QUJetCalc.hasDerivAt_fδ_comp χ hc hd (step a b t) (step x y t)
      (hl.trans_le (hp t ht))
    have he : HasDerivAt F d t := hd'
    refine ⟨he.differentiableAt, ?_⟩
    rw [he.deriv, Real.norm_eq_abs, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le (hp t ht) 2) (abs_nonneg d)).trans
      (hb'.trans (by linarith))
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (H t ht).1) (fun t ht => (H t ht).2)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [F, interp, Real.norm_eq_abs] using h


theorem ratio_diff (hl : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hab : |b-a| ≤ v) (hxy : |y-x| ≤ 2*v) (hx : |x/a| ≤ 2) :
    |y/b - x/a| ≤ 4 * v / m := by
  have hp := hl.trans_le ha
  have hq := hl.trans_le hb
  have hv := (abs_nonneg _).trans hab
  rw [show y/b - x/a = (y-x - (x/a)*(b-a))/b by field_simp; ring,
    abs_div, abs_of_pos hq]
  apply div_le_div₀ (by positivity) _ hl hb
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add hxy (mul_le_mul hx hab (abs_nonneg _) (by norm_num))).trans_eq (by ring)

theorem filter_diff (hd : ∀ t, |deriv χ.χ t| ≤ 24)
    (hl : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hab : |b-a| ≤ v) (hxy : |y-x| ≤ 2*v) :
    |(1-χ.χ (y/b)) - (1-χ.χ (x/a))| ≤ 96 * v / m := by
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  have hv := (abs_nonneg _).trans hab
  by_cases h : 2 ≤ |x/a| ∧ 2 ≤ |y/b|
  · rw [χ.one _ h.1, χ.one _ h.2, sub_self, abs_zero]
    positivity
  have hr : |y/b - x/a| ≤ 4*v/m := by
    by_cases hx : |x/a| ≤ 2
    · exact ratio_diff hl ha hb hab hxy hx
    · rw [abs_sub_comm]
      exact ratio_diff hl hb ha (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
        (le_of_not_ge (fun hy => h ⟨(lt_of_not_ge hx).le, hy⟩))
  have hh := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => QUJetCalc.differentiable χ t)
    (fun t _ => by rw [Real.norm_eq_abs]; exact hd t)
    (Set.mem_univ (x/a)) (Set.mem_univ (y/b))
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 24)).trans_eq (by ring))

end QAPair
