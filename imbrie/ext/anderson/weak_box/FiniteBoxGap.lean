import imbrie.ext.anderson.weak_box.BoundaryPairing
import imbrie.ext.anderson.weak_box.RatioOperator
import imbrie.ext.anderson.weak_box.CorrelatorMeasurability

/-! Finite-box gap estimate with arbitrary, potentially energy-dependent exterior laws. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace AndersonTransfer.Boundary

/-- The RHS of the finite path pairing has a geometric bound for every real energy. -/
theorem finite_gap_density_bound (μₗ μᵣ : Measure ℝ) [IsProbabilityMeasure μₗ] [IsProbabilityMeasure μᵣ]
    (E W : ℝ) (hW : 0 < W) (n : ℕ) :
    (∫⁻ s, (ratioDensity E (siteDensity W))^[n] (firstRatioDensity E (siteDensity W) μᵣ) s *
      exteriorDensity E (siteDensity W) μₗ s) ≤ ENNReal.ofReal ((1/(2*W)) * (boxKappa W)^(n/2)) := by
  let := Box.boxLaw_probability hW
  have hfirst := firstRatioBoundary_represents μᵣ E W hW
  have hr : RatioOperator.Represents (firstRatioDensity E (siteDensity W) μᵣ)
      (reciprocalIsometry (boxBoundary μᵣ E W hW)) :=
    ⟨hfirst.mono fun _ h => h.1, hfirst.mono fun _ h => h.2⟩
  have hμ : Box.boxLaw W = volume.withDensity (siteDensity W) := boxLaw_eq_repository hW
  have ha := RatioOperator.ratio_iterate (Box.boxLaw W) E hμ (siteDensity_measurable W)
    (firstRatioDensity_measurable E (siteDensity_measurable W) μᵣ) hr n
  apply box_gap_bound_of_represents μₗ μᵣ E W hW n
  exact ha.finite.and ha.value

/-- The same estimate for the actual (n+1)-site product of independent box potentials. -/
theorem finite_gap_path_bound (μₗ μᵣ : Measure ℝ) [IsProbabilityMeasure μₗ] [IsProbabilityMeasure μᵣ]
    (E W : ℝ) (hW : 0 < W) (n : ℕ) :
    (∫⁻ u, ∫⁻ v, ratioPath E (exteriorDensity E (siteDensity W) μₗ) (n+1) v u
      ∂(Measure.pi fun _ => Anderson.boxLaw W) ∂μᵣ) ≤
        ENNReal.ofReal ((1/(2*W)) * (boxKappa W)^(n/2)) := by
  let : IsProbabilityMeasure (volume.withDensity (siteDensity W)) := Anderson.isProbabilityMeasure_boxLaw hW
  rw [show Anderson.boxLaw W = volume.withDensity (siteDensity W) from rfl,
    finite_gap_pairing E (siteDensity_measurable W) μₗ μᵣ n]
  exact finite_gap_density_bound μₗ μᵣ E W hW n

/-- The two exterior probability laws may vary with energy. The bound retains the full energy interval. -/
theorem finite_gap_energy_bound (μₗ μᵣ : ℝ → Measure ℝ)
    [∀ E, IsProbabilityMeasure (μₗ E)] [∀ E, IsProbabilityMeasure (μᵣ E)]
    (W : ℝ) (hW : 0 < W) (n : ℕ) :
    (∫⁻ E in Icc (-(W+2)) (W+2), ∫⁻ u, ∫⁻ v,
      ratioPath E (exteriorDensity E (siteDensity W) (μₗ E)) (n+1) v u
      ∂(Measure.pi fun _ => Anderson.boxLaw W) ∂(μᵣ E)) ≤
        ENNReal.ofReal (((2*W+4)/(2*W)) * (boxKappa W)^(n/2)) := by
  apply box_energy_lintegral _ W hW n
  exact fun E _ => finite_gap_path_bound (μₗ E) (μᵣ E) E W hW n


/-- The final spectral-to-path input, restricted to distinct sites in increasing order. -/
abbrev OrderedBoxCorrelatorBound (W : ℝ) : Prop :=
  ∀ (L : ℕ) (x y : Fin L), x < y →
    (∫⁻ v, ENNReal.ofReal (Anderson.eigenfunctionCorrelator v x y)
      ∂(Measure.pi fun _ : Fin L => Anderson.boxLaw W)) ≤
        ENNReal.ofReal (((2*W+4)/(2*W)) * (boxKappa W)^((y.val-x.val-1)/2))

def decayRatio (W : ℝ) : ℝ := Real.sqrt (boxKappa W)
def amplitudePrefactor (W : ℝ) : ℝ := ((2*W+4)/(2*W)) * (boxKappa W)⁻¹
def decayExponent (W : ℝ) : ℝ := -Real.log (decayRatio W)

theorem box_decay_constants (W : ℝ) (hW : 0 < W) :
    1 ≤ amplitudePrefactor W ∧ 0 < decayRatio W ∧ decayRatio W < 1 ∧ 0 < decayExponent W := by
  obtain ⟨hk, hk1⟩ := boxKappa_bounds W hW
  have hC : 1 ≤ (2*W+4)/(2*W) := (one_le_div (by positivity)).mpr (by linarith)
  have hp : 1 ≤ amplitudePrefactor W := by
    change 1 ≤ _ * _
    exact one_le_mul_of_one_le_of_one_le hC ((one_le_inv₀ hk).mpr hk1.le)
  have hq : 0 < decayRatio W := Real.sqrt_pos.mpr hk
  have hq1 : decayRatio W < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hk1)
  exact ⟨hp, hq, hq1, neg_pos.mpr (Real.log_neg hq hq1)⟩

theorem decayRatio_pow (W : ℝ) (hW : 0 < W) (n : ℕ) :
    decayRatio W ^ n = Real.exp (-decayExponent W * n) := by
  rw [decayExponent, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (box_decay_constants W hW).2.1]

theorem box_mean_correlator_of_ordered_bound (W : ℝ) (hW : 0 < W) (h : OrderedBoxCorrelatorBound W)
    (L : ℕ) (x y : Fin L) :
    (∫ v, Anderson.eigenfunctionCorrelator v x y ∂(Measure.pi fun _ : Fin L => Anderson.boxLaw W))
      ≤ amplitudePrefactor W * (decayRatio W) ^ Nat.dist x.val y.val := by
  let := Anderson.isProbabilityMeasure_boxLaw hW
  obtain ⟨hk, hk1⟩ := boxKappa_bounds W hW
  let C := (2*W+4)/(2*W)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ordered (a b : Fin L) (hab : a < b) :
      (∫ v, Anderson.eigenfunctionCorrelator v a b ∂(Measure.pi fun _ : Fin L => Anderson.boxLaw W))
        ≤ amplitudePrefactor W * decayRatio W ^ (b.val - a.val) := by
    let n := b.val-a.val-1
    have hn : n+1 = b.val-a.val := by dsimp [n]; change a.val < b.val at hab; omega
    have hh := h L a b hab
    rw [← ofReal_integral_eq_lintegral_ofReal (Anderson.integrable_eigenfunctionCorrelator _ a b)
      (Eventually.of_forall fun v => Anderson.eigenfunctionCorrelator_nonneg v a b)] at hh
    have hh' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (pow_nonneg hk.le _))).mp hh
    have hg := rate_conversion (boxKappa W) hk hk1.le n
    calc
      _ ≤ C * (boxKappa W) ^ (n / 2) := hh'
      _ ≤ C * ((boxKappa W)⁻¹ * decayRatio W ^ (n+1)) := mul_le_mul_of_nonneg_left hg hC
      _ = _ := by rw [hn, amplitudePrefactor, ← mul_assoc]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [Nat.dist_eq_sub_of_le hxy.le]
    exact ordered x y hxy
  · simpa [Anderson.eigenfunctionCorrelator_self] using (box_decay_constants W hW).1
  · simp_rw [Anderson.eigenfunctionCorrelator_comm _ x y]
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hyx.le]
    exact ordered y x hyx

/-- Geometric bound with explicit witnesses, including the full time supremum and infinite i.i.d. law. -/
theorem box_timeSup_of_ordered_bound (W : ℝ) (hW : 0 < W) (h : OrderedBoxCorrelatorBound W)
    (L : ℕ) (x y : Fin L) :
    letI := Anderson.isProbabilityMeasure_boxLaw hW
    (∫ ω, Anderson.timeSup (fun i : Fin L => ω i.val) x y ∂(Anderson.disorderLaw (Anderson.boxLaw W)))
      ≤ amplitudePrefactor W * decayRatio W ^ Nat.dist x.val y.val := by
  let := Anderson.isProbabilityMeasure_boxLaw hW
  rw [Anderson.integral_timeSup_first_sites]
  apply (integral_mono_of_nonneg _ (Anderson.integrable_eigenfunctionCorrelator _ x y)
    (Eventually.of_forall fun v => Anderson.timeSup_le_eigenfunctionCorrelator v x y)).trans
    (box_mean_correlator_of_ordered_bound W hW h L x y)
  apply Eventually.of_forall
  intro v
  apply (norm_nonneg (Anderson.transition v x y 0)).trans
  exact le_ciSup (show BddAbove (Set.range fun t => ‖Anderson.transition v x y t‖) from
    ⟨1, fun _ ⟨t,ht⟩ => ht ▸ Anderson.norm_transition_le_one v x y t⟩) 0

theorem box_dynamicalLocalization_of_ordered_bound (W : ℝ) (hW : 0 < W) (h : OrderedBoxCorrelatorBound W) :
    letI := Anderson.isProbabilityMeasure_boxLaw hW
    Anderson.DynamicalLocalization (Anderson.boxLaw W) := by
  let := Anderson.isProbabilityMeasure_boxLaw hW
  obtain ⟨hA,hq,hq1,_⟩ := box_decay_constants W hW
  exact ⟨amplitudePrefactor W, decayRatio W, zero_le_one.trans hA, hq.le, hq1,
    box_timeSup_of_ordered_bound W hW h⟩

end AndersonTransfer.Boundary
