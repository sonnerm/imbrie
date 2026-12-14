import imbrie.BirthStage

set_option autoImplicit false
noncomputable section
namespace QPDerFd
open ImbrieModel
open Birth.Stage (Cutoff)

lemma cutoff_diff (χ : Cutoff) : Differentiable ℝ χ.χ :=
  χ.smooth.differentiable (by simp)

/-- near a point with `|g u| < δ u` the window vanishes -/
lemma fδ_eventually_zero (χ : Cutoff) {δ g : ℝ → ℝ} {u : ℝ} (hδ : DifferentiableAt ℝ δ u)
    (hg : DifferentiableAt ℝ g u) (hpos : 0 < δ u) (hlt : |g u| < δ u) :
    (fun v => χ.fδ (δ v) (g v)) =ᶠ[nhds u] fun _ => (0 : ℝ) := by
  have hδc := hδ.continuousAt
  have hgc := hg.continuousAt
  have h1 : ∀ᶠ v in nhds u, |g v| < δ v := by
    have : ContinuousAt (fun v => δ v - |g v|) u := hδc.sub hgc.abs
    have h := this.eventually (lt_mem_nhds (show (0 : ℝ) < δ u - |g u| by linarith))
    filter_upwards [h] with v hv using by simpa using hv
  have h2 : ∀ᶠ v in nhds u, 0 < δ v := hδc.eventually (lt_mem_nhds hpos)
  filter_upwards [h1, h2] with v hv hv2
  have : |g v / δ v| ≤ 1 := by
    rw [abs_div, abs_of_pos hv2, div_le_one hv2]; exact hv.le
  simp [Cutoff.fδ, χ.zero _ this]

/-- the derivative of the window at a point with `δ u ≤ |g u|` -/
lemma hasDerivAt_fδ (χ : Cutoff) {δ g : ℝ → ℝ} {u : ℝ} (hδ : DifferentiableAt ℝ δ u)
    (hg : DifferentiableAt ℝ g u) (hpos : 0 < δ u) (hne : g u ≠ 0) :
    HasDerivAt (fun v => χ.fδ (δ v) (g v))
      ((deriv χ.χ (g u / δ u) * ((deriv g u * δ u - g u * deriv δ u) / δ u ^ 2) * g u
        - χ.χ (g u / δ u) * deriv g u) / g u ^ 2) u := by
  have hq : HasDerivAt (fun v => g v / δ v) ((deriv g u * δ u - g u * deriv δ u) / δ u ^ 2) u :=
    hg.hasDerivAt.div hδ.hasDerivAt hpos.ne'
  have hc : HasDerivAt (fun v => χ.χ (g v / δ v))
      (deriv χ.χ (g u / δ u) * ((deriv g u * δ u - g u * deriv δ u) / δ u ^ 2)) u :=
    HasDerivAt.comp_of_eq u ((cutoff_diff χ _).hasDerivAt) hq rfl
  exact hc.div hg.hasDerivAt hne

lemma alg_bound {C0 C1 c0 c1 d a a' d' : ℝ} (hd : 0 < d) (ha : d ≤ |a|) (h0 : |c0| ≤ C0)
    (h1 : |c1| ≤ C1) :
    |(c1 * ((a' * d - a * d') / d ^ 2) * a - c0 * a') / a ^ 2|
      ≤ ((C0 + C1) * |a'| + C1 * |d'|) / d ^ 2 := by
  have hapos : 0 < |a| := lt_of_lt_of_le hd ha
  have hane : a ≠ 0 := abs_pos.mp hapos
  have hC0 : 0 ≤ C0 := (abs_nonneg _).trans h0
  have hC1 : 0 ≤ C1 := (abs_nonneg _).trans h1
  have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
  have e : (c1 * ((a' * d - a * d') / d ^ 2) * a - c0 * a') / a ^ 2
      = (c1 * a' / d) / a - c1 * d' / d ^ 2 - c0 * a' / a ^ 2 := by
    field_simp
  rw [e]
  have t1 : |(c1 * a' / d) / a| ≤ C1 * |a'| / d ^ 2 := by
    have e1 : |c1 * a' / d / a| = |c1| * |a'| / (d * |a|) := by
      rw [abs_div, abs_div, abs_mul, abs_of_pos hd, div_div]
    rw [e1, div_le_div_iff₀ (mul_pos hd hapos) hd2]
    have hda : d ^ 2 ≤ d * |a| := by rw [sq]; exact mul_le_mul_of_nonneg_left ha hd.le
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) hd2.le).trans
      (mul_le_mul_of_nonneg_left hda (mul_nonneg hC1 (abs_nonneg _)))
  have t2 : |c1 * d' / d ^ 2| ≤ C1 * |d'| / d ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos hd2]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) hd2.le
  have t3 : |c0 * a' / a ^ 2| ≤ C0 * |a'| / d ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_ne_zero hane)]
    have hda : d ^ 2 ≤ a ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ hd.le ha 2
    rw [div_le_div_iff₀ (sq_pos_of_ne_zero hane) hd2]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h0 (abs_nonneg _)) hd2.le).trans
      (mul_le_mul_of_nonneg_left hda (mul_nonneg hC0 (abs_nonneg _)))
  calc |(c1 * a' / d) / a - c1 * d' / d ^ 2 - c0 * a' / a ^ 2|
      ≤ |(c1 * a' / d) / a| + |c1 * d' / d ^ 2| + |c0 * a' / a ^ 2| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ C1 * |a'| / d ^ 2 + C1 * |d'| / d ^ 2 + C0 * |a'| / d ^ 2 :=
        add_le_add (add_le_add t1 t2) t3
    _ = ((C0 + C1) * |a'| + C1 * |d'|) / d ^ 2 := by ring

/-- **The derivative of a moving window.** -/
theorem deriv_fδ_le (χ : Cutoff) {C0 C1 : ℝ} (h0 : ∀ t, |χ.χ t| ≤ C0) (h1 : ∀ t, |deriv χ.χ t| ≤ C1)
    {δ g : ℝ → ℝ} {u : ℝ} (hδ : DifferentiableAt ℝ δ u) (hg : DifferentiableAt ℝ g u) (hpos : 0 < δ u) :
    |deriv (fun v => χ.fδ (δ v) (g v)) u| ≤ ((C0 + C1) * |deriv g u| + C1 * |deriv δ u|) / δ u ^ 2 := by
  have hC0 : 0 ≤ C0 := (abs_nonneg _).trans (h0 0)
  have hC1 : 0 ≤ C1 := (abs_nonneg _).trans (h1 0)
  rcases lt_or_ge |g u| (δ u) with hlt | hge
  · rw [(fδ_eventually_zero χ hδ hg hpos hlt).deriv_eq]
    simp only [deriv_const, abs_zero]
    exact div_nonneg (add_nonneg (mul_nonneg (add_nonneg hC0 hC1) (abs_nonneg _))
      (mul_nonneg hC1 (abs_nonneg _))) (sq_nonneg _)
  · have hne : g u ≠ 0 := abs_pos.mp (lt_of_lt_of_le hpos hge)
    rw [(hasDerivAt_fδ χ hδ hg hpos hne).deriv]
    exact alg_bound hpos hge (h0 _) (h1 _)

/-- the window is differentiable wherever the scale is positive and both inputs are -/
theorem differentiableAt_fδ (χ : Cutoff) {δ g : ℝ → ℝ} {u : ℝ} (hδ : DifferentiableAt ℝ δ u)
    (hg : DifferentiableAt ℝ g u) (hpos : 0 < δ u) : DifferentiableAt ℝ (fun v => χ.fδ (δ v) (g v)) u := by
  rcases lt_or_ge |g u| (δ u) with hlt | hge
  · exact ((differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (fδ_eventually_zero χ hδ hg hpos hlt))
  · have hne : g u ≠ 0 := abs_pos.mp (lt_of_lt_of_le hpos hge)
    exact (hasDerivAt_fδ χ hδ hg hpos hne).differentiableAt


/-! ## The slope of the witness cutoff -/

lemma hasDerivAt_glue (x : ℝ) :
    HasDerivAt expNegInvGlue ((x⁻¹) ^ 2 * expNegInvGlue x) x := by
  have := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) x
  simpa using this

lemma glue_pos {x : ℝ} (h : 0 < x) : expNegInvGlue x = Real.exp (-x⁻¹) := by
  simp [expNegInvGlue, not_le.2 h]

/-- the quotient weight `A B / (A + B)^2` against the squared inverse -/
lemma key_bound {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    (x⁻¹) ^ 2 * (expNegInvGlue x * expNegInvGlue (1 - x) /
      (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) ≤ 8 := by
  have h1x : 0 < 1 - x := by linarith
  rw [glue_pos h0, glue_pos h1x]
  set A := Real.exp (-x⁻¹) with hA
  set B := Real.exp (-(1 - x)⁻¹) with hB
  have hApos : 0 < A := Real.exp_pos _
  have hBpos : 0 < B := Real.exp_pos _
  have hAB2 : 0 < (A + B) ^ 2 := sq_pos_of_pos (add_pos hApos hBpos)
  have hr1 : A * B / (A + B) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hAB2 (by norm_num)]
    have hE : (A + B) ^ 2 - 4 * (A * B) = (A - B) ^ 2 := by ring
    linarith [sq_nonneg (A - B)]
  have hr2 : A * B / (A + B) ^ 2 ≤ A / B := by
    rw [div_le_div_iff₀ hAB2 hBpos, mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hBpos.le (le_add_of_nonneg_left hApos.le) 2) hApos.le
  have hr0 : 0 ≤ A * B / (A + B) ^ 2 := div_nonneg (mul_nonneg hApos.le hBpos.le) hAB2.le
  rcases le_or_gt (1 / 2) x with hx | hx
  · have hxi : (x⁻¹) ^ 2 ≤ 4 := by
      have h1' : x⁻¹ ≤ 2 := by rw [inv_le_comm₀ h0 (by norm_num)]; linarith
      calc (x⁻¹) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr h0.le) h1' 2
        _ = 4 := by norm_num
    exact (mul_le_mul hxi hr1 hr0 (by norm_num)).trans (by norm_num)
  · have hy : 2 < x⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) h0]; linarith
    set y := x⁻¹ with hy'
    have hAB : A / B ≤ Real.exp (2 - y) := by
      rw [hA, hB, ← Real.exp_sub]
      apply Real.exp_le_exp.mpr
      have : (1 - x)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ h1x (by norm_num)]; linarith
      linarith
    rcases le_or_gt y 4 with h4 | h4
    · have hy2 : y ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
      exact (mul_le_mul hy2 hr1 hr0 (by norm_num)).trans (by norm_num)
    · have hz : 0 ≤ y - 2 := by linarith
      have hq := Real.quadratic_le_exp_of_nonneg hz
      have hexp : Real.exp (2 - y) * Real.exp (y - 2) = 1 := by
        rw [← Real.exp_add]; simp
      have hep2 : 0 < Real.exp (2 - y) := Real.exp_pos _
      have hlow : (y - 2) ^ 2 / 2 ≤ Real.exp (y - 2) := by linarith
      have hfin : y ^ 2 * Real.exp (2 - y) ≤ 8 := by
        have h2 : (y - 2) ^ 2 / 2 * Real.exp (2 - y) ≤ 1 :=
          (mul_le_mul_of_nonneg_right hlow hep2.le).trans_eq (by rw [mul_comm, hexp])
        have h3 : y ^ 2 ≤ 8 * ((y - 2) ^ 2 / 2) := by
          have hpos : 0 ≤ (y - 4) * (3 * y - 4) := mul_nonneg (by linarith) (by linarith)
          have hE : 8 * ((y - 2) ^ 2 / 2) - y ^ 2 = (y - 4) * (3 * y - 4) := by ring
          linarith
        calc y ^ 2 * Real.exp (2 - y) ≤ 8 * ((y - 2) ^ 2 / 2) * Real.exp (2 - y) :=
              mul_le_mul_of_nonneg_right h3 hep2.le
          _ = 8 * ((y - 2) ^ 2 / 2 * Real.exp (2 - y)) := by ring
          _ ≤ 8 * 1 := mul_le_mul_of_nonneg_left h2 (by norm_num)
          _ = 8 := by norm_num
      exact (mul_le_mul_of_nonneg_left (hr2.trans hAB) (sq_nonneg y)).trans hfin

lemma smoothTransition_hasDerivAt {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt Real.smoothTransition
      (expNegInvGlue x * expNegInvGlue (1 - x) *
        ((x⁻¹) ^ 2 + ((1 - x)⁻¹) ^ 2) / (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x := by
  have h1x : 0 < 1 - x := by linarith
  have hA := hasDerivAt_glue x
  have hB : HasDerivAt (fun y => expNegInvGlue (1 - y))
      (((1 - x)⁻¹) ^ 2 * expNegInvGlue (1 - x) * (-1)) x := by
    have := (hasDerivAt_glue (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
    exact this.congr_deriv (by ring)
  have hpos : expNegInvGlue x + expNegInvGlue (1 - x) ≠ 0 :=
    (add_pos (expNegInvGlue.pos_of_pos h0) (expNegInvGlue.pos_of_pos h1x)).ne'
  have := hA.div (hA.add hB) hpos
  unfold Real.smoothTransition
  convert this using 1
  simp only [Pi.add_apply]
  field_simp
  ring

lemma deriv_smooth_inside {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    |deriv Real.smoothTransition x| ≤ 16 := by
  rw [(smoothTransition_hasDerivAt h0 h1).deriv]
  have h1x : 0 < 1 - x := by linarith
  have k1 := key_bound h0 h1
  have k2 := key_bound h1x (by linarith)
  have e : (1 - (1 - x)) = x := by ring
  rw [e] at k2
  set A := expNegInvGlue x
  set B := expNegInvGlue (1 - x)
  have hApos : 0 < A := expNegInvGlue.pos_of_pos h0
  have hBpos : 0 < B := expNegInvGlue.pos_of_pos h1x
  have eq : A * B * ((x⁻¹) ^ 2 + ((1 - x)⁻¹) ^ 2) / (A + B) ^ 2
      = (x⁻¹) ^ 2 * (A * B / (A + B) ^ 2) + ((1 - x)⁻¹) ^ 2 * (B * A / (B + A) ^ 2) := by
    rw [add_comm B A, mul_comm B A]; ring
  rw [eq, abs_of_nonneg (by positivity)]
  linarith

lemma deriv_smooth_outside {x : ℝ} (h : x ≤ 0 ∨ 1 ≤ x) : deriv Real.smoothTransition x = 0 := by
  have hd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
  rcases h with h | h
  · rcases lt_or_eq_of_le h with h | h
    · have : Real.smoothTransition =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [gt_mem_nhds h] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [this.deriv_eq]; simp
    · subst h
      refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.smoothTransition.zero_of_nonpos le_rfl]
      exact Real.smoothTransition.nonneg y
  · rcases lt_or_eq_of_le h with h | h
    · have : Real.smoothTransition =ᶠ[nhds x] fun _ => (1 : ℝ) := by
        filter_upwards [lt_mem_nhds h] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [this.deriv_eq]; simp
    · subst h
      refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.smoothTransition.one_of_one_le le_rfl]
      exact Real.smoothTransition.le_one y

/-- **An explicit bound on the slope of the witness cutoff.** -/
theorem witness_deriv_le (t : ℝ) : |deriv Cutoff.witness.χ t| ≤ 64 := by
  have hd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
  have hc : HasDerivAt Cutoff.witness.χ (deriv Real.smoothTransition (t ^ 2 - 1) * (2 * t)) t := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).sub_const 1)
    exact HasDerivAt.comp (h := fun t : ℝ => t ^ 2 - 1) t (hd (t ^ 2 - 1)).hasDerivAt h1
  rw [hc.deriv]
  by_cases h : 0 < t ^ 2 - 1 ∧ t ^ 2 - 1 < 1
  · have hsm := deriv_smooth_inside h.1 h.2
    have ht : |2 * t| ≤ 3 := by
      have hsq : (2 * t) ^ 2 ≤ 3 ^ 2 := by
        have hE : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
        linarith [h.2]
      exact abs_le_of_sq_le_sq hsq (by norm_num)
    rw [abs_mul]
    exact (mul_le_mul hsm ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · have hout : t ^ 2 - 1 ≤ 0 ∨ 1 ≤ t ^ 2 - 1 := by
      rcases not_and_or.mp h with h | h
      · left; exact not_lt.mp h
      · right; exact not_lt.mp h
    rw [deriv_smooth_outside hout]
    simp

theorem witness_le_one (t : ℝ) : |Cutoff.witness.χ t| ≤ 1 := by
  change |Real.smoothTransition _| ≤ 1
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

end QPDerFd
