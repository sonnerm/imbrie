import Mathlib

/-! The reflected convolution operator in the one-dimensional Anderson transfer
formula, defined directly on complex L² by averaging translated reflections. -/

open MeasureTheory Set
open scoped ENNReal

namespace AndersonTransfer.Box

noncomputable abbrev Space := Lp ℂ 2 (volume : Measure ℝ)

private def reflection (E v : ℝ) : C(ℝ, ℝ) :=
  ⟨fun s => E - v - s, by fun_prop⟩

private theorem reflection_preserves (E v : ℝ) :
    MeasurePreserving (reflection E v) volume volume :=
  Measure.measurePreserving_sub_left volume (E - v)

/-- Reflection about (E-v)/2 preserves the L² norm. -/
noncomputable def reflected (E v : ℝ) : Space →ₗᵢ[ℂ] Space :=
  Lp.compMeasurePreservingₗᵢ ℂ (reflection E v) (reflection_preserves E v)

theorem reflected_ae (E v : ℝ) (f : Space) :
    ⇑(reflected E v f) =ᵐ[volume] fun s => f (E - v - s) :=
  Lp.coeFn_compMeasurePreserving f (reflection_preserves E v)

theorem continuous_reflected (E : ℝ) (f : Space) : Continuous (fun v => reflected E v f) := by
  have h : Continuous (reflection E) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous (fun p : ℝ × ℝ => E - p.1 - p.2)
      fun_prop)
  exact (continuous_const (y := f)).compMeasurePreservingLp h
    (reflection_preserves E) (by norm_num)

theorem integrable_reflected (μ : Measure ℝ) [IsProbabilityMeasure μ] (E : ℝ) (f : Space) :
    Integrable (fun v => reflected E v f) μ :=
  (integrable_const ‖f‖).mono' (continuous_reflected E f).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => (LinearIsometry.norm_map (reflected E v) f).le)

private theorem average_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (E : ℝ) (f : Space) :
    ‖∫ v, reflected E v f ∂μ‖ ≤ ‖f‖ := by
  calc
    _ ≤ ∫ v, ‖reflected E v f‖ ∂μ := norm_integral_le_integral_norm _
    _ = ‖f‖ := by simp

/-- Average the translated reflections against the one-site probability law. -/
noncomputable def averaged (μ : Measure ℝ) [IsProbabilityMeasure μ] (E : ℝ) : Space →L[ℂ] Space :=
  LinearMap.mkContinuous
    ({ toFun := fun f => ∫ v, reflected E v f ∂μ
       map_add' := fun f g => by
         simp only [map_add]
         exact integral_add (integrable_reflected μ E f) (integrable_reflected μ E g)
       map_smul' := fun c f => by simp [integral_smul] } : Space →ₗ[ℂ] Space) 1
    (fun f => by rw [one_mul]; exact average_bound μ E f)

theorem averaged_apply (μ : Measure ℝ) [IsProbabilityMeasure μ] (E : ℝ) (f : Space) :
    averaged μ E f = ∫ v, reflected E v f ∂μ := rfl

theorem averaged_opNorm (μ : Measure ℝ) [IsProbabilityMeasure μ] (E : ℝ) :
    ‖averaged μ E‖ ≤ 1 :=
  (averaged μ E).opNorm_le_bound zero_le_one
    (fun f => by simpa only [averaged_apply, one_mul] using average_bound μ E f)

/-- The weak form of the Anderson kernel on arbitrary L² representatives.
The test g determines the resulting L² equivalence class uniquely. -/
theorem averaged_inner (μ : Measure ℝ) [IsProbabilityMeasure μ] (E : ℝ) (f g : Space) :
    inner (𝕜 := ℂ) g (averaged μ E f) =
      ∫ v, (∫ s : ℝ, inner (𝕜 := ℂ) (g s) (f (E-v-s))) ∂μ := by
  rw [averaged_apply, ← integral_inner (integrable_reflected μ E f)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  change inner (𝕜 := ℂ) g (reflected E v f) = _
  rw [MeasureTheory.L2.inner_def (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [reflected_ae E v f] with s hs
  rw [hs]

/-- Uniform probability law on the interval [-W,W] for positive W. -/
noncomputable def boxLaw (W : ℝ) := ProbabilityTheory.cond (volume : Measure ℝ) (Icc (-W) W)

theorem boxLaw_probability {W : ℝ} (hW : 0 < W) : IsProbabilityMeasure (boxLaw W) := by
  apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Icc, ENNReal.ofReal_ne_zero_iff]
    linarith
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

/-- The Anderson box convolution is a contraction at every energy and positive width. -/
theorem box_opNorm (W E : ℝ) (hW : 0 < W) :
    letI := boxLaw_probability hW
    ‖averaged (boxLaw W) E‖ ≤ 1 := by
  let := boxLaw_probability hW
  exact averaged_opNorm (boxLaw W) E

/-- The concrete operator for the uniform law on [-W,W]. -/
noncomputable def box (W E : ℝ) (hW : 0 < W) : Space →L[ℂ] Space :=
  letI := boxLaw_probability hW
  averaged (boxLaw W) E

theorem box_norm_le (W E : ℝ) (hW : 0 < W) (f : Space) :
    ‖box W E hW f‖ ≤ ‖f‖ := by
  let := boxLaw_probability hW
  exact average_bound (boxLaw W) E f

/-- The variance of a reflected translate is exactly the squared norm lost
under averaging. -/
theorem variance (μ : Measure ℝ) [IsProbabilityMeasure μ] (E : ℝ) (f : Space) :
    (∫ v, ‖averaged μ E f - reflected E v f‖ ^ 2 ∂μ) =
      ‖f‖ ^ 2 - ‖averaged μ E f‖ ^ 2 := by
  let h := averaged μ E f
  have hi := (integrable_reflected μ E f).const_inner (𝕜 := ℝ) h
  simp_rw [norm_sub_sq_real, LinearIsometry.norm_map]
  have hminus : Integrable (fun v => ‖h‖ ^ 2 - 2 * inner (𝕜 := ℝ) h (reflected E v f)) μ :=
    (integrable_const (‖h‖^2)).sub (hi.const_mul 2)
  rw [integral_add hminus (integrable_const (‖f‖^2)),
    integral_sub (integrable_const (‖h‖^2)) (hi.const_mul 2), integral_const_mul,
    integral_inner (integrable_reflected μ E f)]
  simp only [integral_const, probReal_univ, one_smul]
  change ‖h‖ ^ 2 - 2 * inner (𝕜 := ℝ) h h + ‖f‖ ^ 2 = ‖f‖ ^ 2 - ‖h‖ ^ 2
  rw [real_inner_self_eq_norm_sq]
  ring

/-- Translation on complex L² with (translate t f)(s) = f(s+t) almost everywhere. -/
noncomputable def translate (t : ℝ) : Space →ₗᵢ[ℂ] Space :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun s : ℝ => s+t) (measurePreserving_add_right volume t)

theorem translate_ae (t : ℝ) (f : Space) :
    ⇑(translate t f) =ᵐ[volume] fun s => f (s+t) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume t)

theorem translate_add (t u : ℝ) (f : Space) :
    translate t (translate u f) = translate (t+u) f := by
  apply Lp.ext
  have hh := (measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq_comp (translate_ae u f)
  filter_upwards [translate_ae t (translate u f), hh, translate_ae (t+u) f] with s ha hb hc
  simpa only [ha, Function.comp_apply, ← hc, add_assoc] using hb

theorem translate_zero (f : Space) : translate 0 f = f := by
  apply Lp.ext
  simpa only [add_zero] using translate_ae 0 f

private theorem reflected_translate_cancel (E v t : ℝ) (f : Space) :
    reflected E (v+t) (translate t f) = reflected E v f := by
  apply Lp.ext
  have hh := (reflection_preserves E (v+t)).quasiMeasurePreserving.ae_eq_comp (translate_ae t f)
  filter_upwards [reflected_ae E (v+t) (translate t f), hh, reflected_ae E v f] with s ha hb hc
  change (translate t f) (E-(v+t)-s) = f (E-(v+t)-s+t) at hb
  rw [ha, hb, hc]
  congr 1
  ring

private theorem translate_reflected (E v t : ℝ) (f : Space) :
    translate t (reflected E v f) = reflected E (v+t) f := by
  apply Lp.ext
  have hh := (measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq_comp (reflected_ae E v f)
  filter_upwards [translate_ae t (reflected E v f), hh, reflected_ae E (v+t) f] with s ha hb hc
  change (reflected E v f) (s+t) = f (E-v-(s+t)) at hb
  rw [ha, hb, hc]
  congr 1
  ring

private theorem translate_distance (E v t : ℝ) (f : Space) :
    ‖translate t f - f‖ = ‖reflected E v f - reflected E (v+t) f‖ := by
  rw [← reflected_translate_cancel E v t f, ← map_sub, LinearIsometry.norm_map]

private theorem integral_boxLaw (W : ℝ) (hW : 0 < W) (D : ℝ → ℝ) :
    (∫ v, D v ∂boxLaw W) = (2*W)⁻¹ * ∫ v in -W..W, D v := by
  rw [boxLaw, ProbabilityTheory.cond, integral_smul_measure, Real.volume_Icc, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by linarith), integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith : -W ≤ W), smul_eq_mul]
  ring_nf

/-- For shifts up to one half-width, overlap of the two averaging intervals
bounds the squared change of the input by eight times its averaging loss. -/
theorem box_shift_short (W E t : ℝ) (hW : 0 < W) (ht : 0 ≤ t) (htW : t ≤ W) (f : Space) :
    ‖translate t f - f‖ ^ 2 ≤ 8 * (‖f‖^2 - ‖box W E hW f‖^2) := by
  let := boxLaw_probability hW
  let h := box W E hW f
  let D := fun v => ‖h - reflected E v f‖^2
  have hcont : Continuous D := ((continuous_const.sub (continuous_reflected E f)).norm.pow 2)
  have hpos (v : ℝ) : 0 ≤ D v := sq_nonneg _
  have tall : (∫ v in -W..W, D v) = (2*W) * (‖f‖^2 - ‖h‖^2) := by
    have hv : (∫ v, D v ∂boxLaw W) = ‖f‖^2 - ‖h‖^2 := variance (boxLaw W) E f
    rw [integral_boxLaw W hW] at hv
    field_simp at hv
    nlinarith
  have pt (v : ℝ) : ‖translate t f - f‖ ^ 2 ≤ 2 * (D v + D (v+t)) := by
    rw [translate_distance E v t f]
    have b := dist_triangle (reflected E v f) h (reflected E (v+t) f)
    simp only [dist_eq_norm] at b
    rw [norm_sub_rev (reflected E v f) h] at b
    have c := pow_le_pow_left₀ (norm_nonneg _) b 2
    dsimp only [D]
    nlinarith [sq_nonneg (‖h - reflected E v f‖ - ‖h - reflected E (v+t) f‖)]
  have hshift : Continuous (fun v => D (v+t)) := hcont.comp (continuous_id.add continuous_const)
  have hle := intervalIntegral.integral_mono (μ := volume) (by linarith : -W ≤ 0)
    (f := fun _ => ‖translate t f-f‖^2) (g := fun v => 2 * (D v + D (v+t)))
    (continuous_const.intervalIntegrable _ _) ((continuous_const.mul (hcont.add hshift)).intervalIntegrable _ _) pt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hcont.intervalIntegrable _ _) (hshift.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right, zero_add, zero_sub, neg_neg, smul_eq_mul] at hle
  have subbound {a b : ℝ} (ha : -W ≤ a) (hab : a ≤ b) (hb : b ≤ W) :=
    intervalIntegral.integral_mono_interval (μ := volume) ha hab hb (Filter.Eventually.of_forall hpos) (hcont.intervalIntegrable _ _)
  have h1 := subbound (a := -W) le_rfl (by linarith : -W ≤ 0) hW.le
  have h2 := subbound (a := -W + t) (by linarith) (by linarith : -W+t ≤ t) htW
  rw [tall] at h1 h2
  change ‖translate t f - f‖ ^ 2 ≤ 8 * (‖f‖^2 - ‖h‖^2)
  exact le_of_mul_le_mul_left (by linarith : W * _ ≤ W * _) hW

/-- A shift of a multiple of t costs at most that multiple times the
single-shift displacement. -/
theorem translate_nat_bound (n : ℕ) (t : ℝ) (f : Space) :
    ‖translate ((n : ℝ)*t) f-f‖ ≤ (n : ℝ)*‖translate t f-f‖ := by
  induction n with
  | zero => simp [translate_zero]
  | succ n ih =>
    let s := (n : ℝ)*t
    have h1 := dist_triangle (translate (s+t) f) (translate s f) f
    simp only [dist_eq_norm, ← translate_add, ← map_sub, LinearIsometry.norm_map] at h1
    rw [Nat.cast_succ, add_mul, one_mul]
    change ‖translate (s+t) f-f‖ ≤ _
    rw [← translate_add]
    linarith

/-- Translation by two is controlled by the averaging loss. The integer is
the number of equal shifts of length at most W. -/
theorem box_shift_two (W E : ℝ) (hW : 0 < W) (f : Space) :
    ‖translate 2 f-f‖ ^ 2 ≤ 8 * (⌈2/W⌉₊ : ℝ)^2 * (‖f‖^2-‖box W E hW f‖^2) := by
  let n := ⌈2/W⌉₊
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.ceil_pos.mpr (by positivity : 0 < 2/W))
  let t : ℝ := 2/n
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htW : t ≤ W := by
    have hceil : 2/W ≤ (n : ℝ) := Nat.le_ceil _
    apply (div_le_iff₀ hn).mpr
    linarith [(div_le_iff₀ hW).mp hceil]
  have H := box_shift_short W E t hW ht htW f
  have H1 := translate_nat_bound n t f
  have heq : (n : ℝ)*t = 2 := by dsimp [t]; field_simp
  rw [heq] at H1
  have H2 := pow_le_pow_left₀ (norm_nonneg _) H1 2
  rw [mul_pow] at H2
  calc
    _ ≤ (n : ℝ)^2 * ‖translate t f-f‖^2 := H2
    _ ≤ (n : ℝ)^2 * (8 * (‖f‖^2-‖box W E hW f‖^2)) :=
      mul_le_mul_of_nonneg_left H (sq_nonneg _)
    _ = _ := by ring

/-- Reflection changes the sign of a translation under averaging. -/
theorem translate_averaged (μ : Measure ℝ) [IsProbabilityMeasure μ] (E t : ℝ) (f : Space) :
    translate t (averaged μ E f) = averaged μ E (translate (-t) f) := by
  rw [averaged_apply, averaged_apply, ← LinearIsometry.integral_comp_comm]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  change translate t (reflected E v f) = reflected E v (translate (-t) f)
  rw [translate_reflected]
  simpa only [add_neg_cancel_right] using (reflected_translate_cancel E (v+t) (-t) f).symm

/-- A translation changes the averaged vector by at most the input displacement. -/
theorem shift_box_le (W E t : ℝ) (hW : 0 < W) (f : Space) :
    ‖translate t (box W E hW f) - box W E hW f‖ ≤ ‖translate t f - f‖ := by
  let := boxLaw_probability hW
  change ‖translate t (averaged (boxLaw W) E f) - averaged (boxLaw W) E f‖ ≤ _
  rw [translate_averaged, ← map_sub]
  calc
    _ ≤ ‖translate (-t) f-f‖ := box_norm_le W E hW _
    _ = ‖translate t (translate (-t) f - f)‖ := ((translate t).norm_map _).symm
    _ = _ := by rw [map_sub, translate_add, add_neg_cancel, translate_zero, norm_sub_rev]

theorem box_output_shift_two (W E : ℝ) (hW : 0 < W) (f : Space) :
    ‖translate 2 (box W E hW f)-box W E hW f‖ ^ 2 ≤
      8 * (⌈2/W⌉₊ : ℝ)^2 * (‖f‖^2-‖box W E hW f‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (shift_box_le W E 2 hW f) 2).trans (box_shift_two W E hW f)

end AndersonTransfer.Box
