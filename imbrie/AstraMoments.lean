import imbrie.PKOutputs

/-! # Logarithmic moments from a measurable radius

Reuse the numerical part of PKMaster and PKMoments from the archived
output argument. No assumption on the measurability of a frame is needed.

`nat_moment`: for a `ℕ`-valued random variable `R` with tail `P{m < R} ≤ T m`, the moment of a
monotone nonnegative `g ∘ R` is at most `g 0 + Σ g(m+1) T m`. `summable_moment`: the series for
`g(m) = [log(e + capOf m)]^p` against the component tail `tailFn` converges (`ζ > 1`). -/

noncomputable section
open MBL MeasureTheory
open scoped ENNReal
namespace AstraMoments
open ImbrieModel.PKOutputs

/-- The right side of eq. `component-tail`, at an integer threshold. -/
def tailFn (C₀ c₀ ζ : ℝ) (m : ℕ) : ℝ := C₀ * Real.exp (-c₀ * Real.log (Real.exp 1 + m) ^ ζ)

/-- The moment bound used for the lmLIOM caps `capOf K_w μ R_i`: with `g(m) = [log(e + capOf m)]^p`,
`g(0) + Σ_m g(m+1) tailFn(m)`, the discrete form of the text's dyadic estimate in the proof of
`lem:logtail-moments`. It depends only on `K_w, μ, C₀, c₀, ζ, p`, so it is uniform in the length,
the site and (when the family's constants are) the origin. -/
def momentConst (Kw μ C₀ c₀ ζ p : ℝ) : ℝ :=
  logCap (Outputs.capOf Kw μ 0) ^ p + ∑' m : ℕ, logCap (Outputs.capOf Kw μ (m + 1)) ^ p * tailFn C₀ c₀ ζ m

theorem nat_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Ω → ℕ) (hR : Measurable R) (g : ℕ → ℝ) (hg0 : ∀ m, 0 ≤ g m) (hg : Monotone g)
    (T : ℕ → ℝ) (hT0 : ∀ m, 0 ≤ T m) (hT : ∀ m, P {ω | m < R ω} ≤ ENNReal.ofReal (T m))
    (hs : Summable fun m => g (m + 1) * T m) :
    Integrable (fun ω => g (R ω)) P ∧ ∫ ω, g (R ω) ∂P ≤ g 0 + ∑' m, g (m + 1) * T m := by
  have _unused := hg
  have hmeas : Measurable fun ω => g (R ω) := (measurable_from_nat (f := g)).comp hR
  have hset : ∀ m : ℕ, MeasurableSet {ω | m < R ω} := fun m =>
    measurableSet_lt measurable_const hR
  let f : ℕ → Ω → ℝ≥0∞ := fun m => Set.indicator {ω | m < R ω} (fun _ => ENNReal.ofReal (g (m + 1)))
  have hpt : ∀ ω, ENNReal.ofReal (g (R ω)) ≤ ENNReal.ofReal (g 0) + ∑' m, f m ω := by
    intro ω
    have hsum : ∑' m, f m ω = ∑ m ∈ Finset.range (R ω), ENNReal.ofReal (g (m + 1)) := by
      rw [tsum_eq_sum (s := Finset.range (R ω))]
      · apply Finset.sum_congr rfl
        intro m hm
        simp only [f, Set.indicator_of_mem (show ω ∈ {ω | m < R ω} from Finset.mem_range.1 hm)]
      · intro m hm
        have : ¬ m < R ω := fun h => hm (Finset.mem_range.2 h)
        simp only [f, Set.indicator_of_notMem (show ω ∉ {ω | m < R ω} from this)]
    rw [hsum]
    rcases Nat.eq_zero_or_pos (R ω) with h | h
    · rw [h]; simp
    · have h1 : g (R ω) ≤ ∑ m ∈ Finset.range (R ω), g (m + 1) := by
        have := Finset.single_le_sum (f := fun m => g (m + 1)) (fun m _ => hg0 (m + 1))
          (Finset.mem_range.2 (Nat.sub_lt h Nat.zero_lt_one))
        simpa [Nat.sub_add_cancel h] using this
      calc ENNReal.ofReal (g (R ω)) ≤ ENNReal.ofReal (∑ m ∈ Finset.range (R ω), g (m + 1)) :=
            ENNReal.ofReal_le_ofReal h1
        _ = ∑ m ∈ Finset.range (R ω), ENNReal.ofReal (g (m + 1)) :=
            ENNReal.ofReal_sum_of_nonneg fun m _ => hg0 (m + 1)
        _ ≤ _ := le_add_self
  have hfm : ∀ m, Measurable (f m) := fun m => measurable_const.indicator (hset m)
  have hL : ∫⁻ ω, ENNReal.ofReal (g (R ω)) ∂P ≤ ENNReal.ofReal (g 0 + ∑' m, g (m + 1) * T m) := by
    calc ∫⁻ ω, ENNReal.ofReal (g (R ω)) ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (g 0) + ∑' m, f m ω) ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal (g 0) + ∑' m, ∫⁻ ω, f m ω ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_tsum fun m => (hfm m).aemeasurable]
      _ ≤ ENNReal.ofReal (g 0) + ∑' m, ENNReal.ofReal (g (m + 1) * T m) := by
          gcongr with m
          simp only [f]
          rw [lintegral_indicator_const (hset m), ENNReal.ofReal_mul (hg0 _)]
          exact mul_le_mul' le_rfl (hT m)
      _ = ENNReal.ofReal (g 0 + ∑' m, g (m + 1) * T m) := by
          rw [ENNReal.ofReal_add (hg0 0) (tsum_nonneg fun m => mul_nonneg (hg0 _) (hT0 m)),
            ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (hg0 _) (hT0 m)) hs]
  have hnn : 0 ≤ g 0 + ∑' m, g (m + 1) * T m :=
    add_nonneg (hg0 0) (tsum_nonneg fun m => mul_nonneg (hg0 _) (hT0 m))
  refine ⟨⟨hmeas.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω => hg0 (R ω))]
    exact lt_of_le_of_lt hL ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => hg0 (R ω))
      hmeas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hnn hL

theorem logCap_capOf_mono {Kw μ p : ℝ} (hKw : 0 ≤ Kw) (hμ : 0 ≤ μ) (hp : 0 < p) :
    Monotone fun m : ℕ => logCap (Outputs.capOf Kw μ m) ^ p := by
  intro a b hab
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hc : Outputs.capOf Kw μ a ≤ Outputs.capOf Kw μ b := by
    unfold Outputs.capOf
    have h1 : 2 * (a : ℝ) + 1 ≤ 2 * b + 1 := by linarith
    have h2 : Real.exp (μ * a) ≤ Real.exp (μ * b) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hab' hμ)
    have h0 : 0 ≤ 2 * Kw := by linarith
    have ha : (0 : ℝ) ≤ 2 * a + 1 := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 h0) h2 (Real.exp_pos _).le
      (mul_nonneg h0 (by positivity))
  have hpos : 0 < Real.exp 1 + max 0 (Outputs.capOf Kw μ a) :=
    add_pos_of_pos_of_nonneg (Real.exp_pos 1) (le_max_left _ _)
  have hl : logCap (Outputs.capOf Kw μ a) ≤ logCap (Outputs.capOf Kw μ b) := by
    unfold logCap
    exact Real.log_le_log hpos (by gcongr)
  have h0 : 0 ≤ logCap (Outputs.capOf Kw μ a) := by
    unfold logCap
    apply Real.log_nonneg
    have := Real.add_one_le_exp (1 : ℝ)
    have := le_max_left 0 (Outputs.capOf Kw μ a)
    linarith
  exact Real.rpow_le_rpow h0 hl hp.le


/-- `q y - c₀ y^ζ` is bounded above on `y ≥ 0`. -/
private theorem exp_aux {c₀ ζ q : ℝ} (hc₀ : 0 < c₀) (hζ : 1 < ζ) (hq : 0 < q) :
    ∃ D : ℝ, ∀ y : ℝ, 0 ≤ y → q * y - c₀ * y ^ ζ ≤ D := by
  set s : ℝ := (q / c₀) ^ (1 / (ζ - 1)) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg (div_pos hq hc₀).le _
  refine ⟨q * s, fun y hy => ?_⟩
  have hy0 : 0 ≤ y ^ ζ := Real.rpow_nonneg hy _
  rcases le_or_gt y s with h | h
  · linarith [mul_le_mul_of_nonneg_left h hq.le, mul_nonneg hc₀.le hy0]
  · have hypos : 0 < y := lt_of_le_of_lt hs0 h
    have hsζ : s ^ (ζ - 1) = q / c₀ := by
      rw [hs, ← Real.rpow_mul (div_pos hq hc₀).le, one_div, inv_mul_cancel₀ (by linarith), Real.rpow_one]
    have h1 : s ^ (ζ - 1) ≤ y ^ (ζ - 1) := Real.rpow_le_rpow hs0 h.le (by linarith)
    have h2 : y ^ ζ = y ^ (ζ - 1) * y := by
      rw [← Real.rpow_add_one hypos.ne']; congr 1; ring
    rw [hsζ] at h1
    have h3 : q / c₀ * y ≤ y ^ (ζ - 1) * y := mul_le_mul_of_nonneg_right h1 hypos.le
    have h4 : c₀ * (q / c₀ * y) = q * y := by rw [← mul_assoc, mul_div_cancel₀ _ hc₀.ne']
    have h5 := mul_le_mul_of_nonneg_left h3 hc₀.le
    rw [h4, ← h2] at h5
    linarith [mul_nonneg hq.le hs0]

private theorem logCap_capOf_succ_le {Kw μ : ℝ} (hKw : 0 ≤ Kw) (hμ : 0 ≤ μ) (m : ℕ) :
    logCap (Outputs.capOf Kw μ (m + 1)) ≤ ((1 + 10 * Kw) + 1 + μ) * (Real.exp 1 + m) := by
  have he : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  set B : ℝ := 1 + 10 * Kw with hB
  have hB1 : 1 ≤ B := by rw [hB]; linarith
  set E : ℝ := Real.exp (μ * ((m : ℝ) + 1)) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hcap : Outputs.capOf Kw μ (m + 1) = 2 * Kw * (2 * ((m : ℝ) + 1) + 1) * E := by
    unfold Outputs.capOf; push_cast; rfl
  have hcap0 : 0 ≤ Outputs.capOf Kw μ (m + 1) := by rw [hcap]; positivity
  have h1 : Real.exp 1 + Outputs.capOf Kw μ (m + 1) ≤ B * (Real.exp 1 + m) * E := by
    rw [hcap]
    have h2 : Real.exp 1 + 2 * Kw * (2 * ((m : ℝ) + 1) + 1) ≤ B * (Real.exp 1 + m) := by
      rw [hB]; linarith [mul_nonneg hKw hm, mul_nonneg hKw (by linarith : (0:ℝ) ≤ Real.exp 1 - 2)]
    have h3 : 0 ≤ 2 * Kw * (2 * ((m : ℝ) + 1) + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0:ℝ) ≤ E),
      mul_nonneg (by linarith : (0:ℝ) ≤ Real.exp 1) (by linarith : (0:ℝ) ≤ E - 1)]
  have hpos : 0 < Real.exp 1 + (m : ℝ) := by positivity
  unfold logCap
  rw [max_eq_right hcap0]
  have hlog : Real.log (Real.exp 1 + Outputs.capOf Kw μ (m + 1)) ≤
      Real.log B + Real.log (Real.exp 1 + m) + μ * ((m : ℝ) + 1) := by
    calc _ ≤ Real.log (B * (Real.exp 1 + m) * E) :=
          Real.log_le_log (by positivity) h1
      _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), hE,
            Real.log_exp]
  have l1 := Real.log_le_sub_one_of_pos (show 0 < B by linarith)
  have l2 := Real.log_le_sub_one_of_pos hpos
  have hx : 1 ≤ Real.exp 1 + (m : ℝ) := by linarith
  have : μ * ((m : ℝ) + 1) ≤ μ * (Real.exp 1 + m) := by
    apply mul_le_mul_of_nonneg_left _ hμ; linarith
  linarith [mul_le_mul_of_nonneg_left hx (by linarith : (0:ℝ) ≤ B)]

private theorem term_bound {Kw μ c₀ ζ p : ℝ} (hKw : 0 ≤ Kw) (hμ : 0 ≤ μ) (hc₀ : 0 < c₀)
    (hζ : 1 < ζ) (hp : 0 < p) :
    ∃ K : ℝ, ∀ m : ℕ, logCap (Outputs.capOf Kw μ (m + 1)) ^ p *
      Real.exp (-c₀ * Real.log (Real.exp 1 + m) ^ ζ) ≤ K * (1 / (((m : ℝ) + 1) ^ 2)) := by
  obtain ⟨D, hD⟩ := exp_aux hc₀ hζ (show 0 < p + 2 by linarith)
  set A : ℝ := (1 + 10 * Kw) + 1 + μ with hA
  have hA0 : 0 ≤ A := by rw [hA]; linarith
  refine ⟨A ^ p * Real.exp D, fun m => ?_⟩
  have he : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set x : ℝ := Real.exp 1 + m with hx
  have hxpos : 0 < x := by rw [hx]; positivity
  set y : ℝ := Real.log x with hy
  have hy0 : 0 ≤ y := Real.log_nonneg (by rw [hx]; linarith [Real.add_one_le_exp (1:ℝ)])
  have hL0 : 0 ≤ logCap (Outputs.capOf Kw μ (m + 1)) := by
    unfold logCap
    apply Real.log_nonneg
    have := Real.add_one_le_exp (1 : ℝ)
    have := le_max_left 0 (Outputs.capOf Kw μ (m + 1))
    linarith
  have hL := logCap_capOf_succ_le hKw hμ m
  have h1 : logCap (Outputs.capOf Kw μ (m + 1)) ^ p ≤ A ^ p * Real.exp (p * y) := by
    calc _ ≤ (A * x) ^ p := Real.rpow_le_rpow hL0 hL hp.le
      _ = A ^ p * x ^ p := Real.mul_rpow hA0 hxpos.le
      _ = _ := by rw [Real.rpow_def_of_pos hxpos, mul_comm (Real.log x) p]
  have h2 : Real.exp (-c₀ * y ^ ζ) ≤ Real.exp D * Real.exp (-((p + 2) * y)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := hD y hy0
    linarith
  have h3 : Real.exp (p * y) * Real.exp (-((p + 2) * y)) = 1 / x ^ 2 := by
    rw [← Real.exp_add, show p * y + -((p + 2) * y) = -(y + y) by ring, Real.exp_neg, Real.exp_add, hy,
      Real.exp_log hxpos, one_div, sq]
  have h4 : 1 / x ^ 2 ≤ 1 / (((m : ℝ) + 1) ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    rw [hx]; linarith
  have hexp : 0 ≤ Real.exp (-c₀ * y ^ ζ) := (Real.exp_pos _).le
  calc logCap (Outputs.capOf Kw μ (m + 1)) ^ p * Real.exp (-c₀ * y ^ ζ)
      ≤ (A ^ p * Real.exp (p * y)) * (Real.exp D * Real.exp (-((p + 2) * y))) :=
        mul_le_mul h1 h2 hexp (by positivity)
    _ = A ^ p * Real.exp D * (Real.exp (p * y) * Real.exp (-((p + 2) * y))) := by ring
    _ = A ^ p * Real.exp D * (1 / x ^ 2) := by rw [h3]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

theorem summable_moment {Kw μ C₀ c₀ ζ p : ℝ} (hKw : 0 ≤ Kw) (hμ : 0 ≤ μ) (hc₀ : 0 < c₀)
    (hζ : 1 < ζ) (hp : 0 < p) :
    Summable fun m : ℕ => logCap (Outputs.capOf Kw μ (m + 1)) ^ p * tailFn C₀ c₀ ζ m := by
  obtain ⟨K, hK⟩ := term_bound hKw hμ hc₀ hζ hp
  have hsq : Summable fun m : ℕ => 1 / (((m : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa using this
  have hbase : Summable fun m : ℕ => logCap (Outputs.capOf Kw μ (m + 1)) ^ p *
      Real.exp (-c₀ * Real.log (Real.exp 1 + m) ^ ζ) := by
    refine Summable.of_nonneg_of_le (fun m => ?_) hK (hsq.mul_left K)
    have hL0 : 0 ≤ logCap (Outputs.capOf Kw μ (m + 1)) := by
      unfold logCap
      apply Real.log_nonneg
      have := Real.add_one_le_exp (1 : ℝ)
      have := le_max_left 0 (Outputs.capOf Kw μ (m + 1))
      linarith
    exact mul_nonneg (Real.rpow_nonneg hL0 _) (Real.exp_pos _).le
  have := hbase.mul_left C₀
  refine this.congr fun m => ?_
  unfold tailFn
  ring

theorem momentConst_nonneg {Kw μ C₀ c₀ ζ p : ℝ} (hC₀ : 0 ≤ C₀) :
    0 ≤ momentConst Kw μ C₀ c₀ ζ p := by
  unfold momentConst
  have h0 : 0 ≤ logCap (Outputs.capOf Kw μ 0) ^ p := by
    apply Real.rpow_nonneg
    unfold logCap
    apply Real.log_nonneg
    have := Real.add_one_le_exp (1 : ℝ)
    have := le_max_left 0 (Outputs.capOf Kw μ 0)
    linarith
  refine add_nonneg h0 (tsum_nonneg fun m => mul_nonneg ?_ ?_)
  · apply Real.rpow_nonneg
    unfold logCap
    apply Real.log_nonneg
    have := Real.add_one_le_exp (1 : ℝ)
    have := le_max_left 0 (Outputs.capOf Kw μ (m + 1))
    linarith
  · unfold tailFn
    exact mul_nonneg hC₀ (Real.exp_pos _).le

end AstraMoments
