import imbrie.ext.anderson.weak_box.BoxRatioPath
import imbrie.ext.anderson.weak_box.SegmentAverage
import imbrie.ext.anderson.weak_box.BoxSupport
import imbrie.ext.anderson.weak_box.FiniteBoxGap

/-! Finite-volume dynamical localization for all positive box widths. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Anderson
open AndersonTransfer Boundary

private theorem plainRatio_fixed_measurable (E : ℝ) (n : ℕ) :
    Measurable (fun v : Fin n → ℝ => plainRatio E n v 0) := by
  have hm : Measurable (fun v : Fin n → ℝ => (E, v, (0:ℝ))) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  exact (measurable_plainRatio n).comp hm

/-- Disorder-averaged absolute eigenfunction correlator, for ordered distinct sites.
The exterior distributions are the two push-forward laws of the exact finite sample. -/
theorem weakBox_ordered_correlator (W : ℝ) (hW : 0 < W) : OrderedBoxCorrelatorBound W := by
  let := isProbabilityMeasure_boxLaw hW
  intro L x y hxy
  let ν := boxLaw W
  let μ := Sites.law ν L
  let I := Icc (-(W+2)) (W+2)
  let d := y.val-x.val
  let Q := fun w : Fin L → ℝ => ENNReal.ofReal (eigenfunctionCorrelator w x y)
  let F := fun (w : Fin L → ℝ) (E : ℝ) =>
    ratioPath E (fun t => siteDensity W (E-plainRatio E x.val (leftSegment w x) 0-t))
      d (gapSegment w x y) (plainRatio E y.rev.val (rightExterior w y) 0)
  have hmQ : Measurable Q := ENNReal.measurable_ofReal.comp (measurable_eigenfunctionCorrelator x y)
  have hmF : Measurable (Function.uncurry F) := measurable_box_path_kernel x y W
  have hd : d-1+1 = d := by dsimp [d]; have := Fin.lt_def.mp hxy; omega
  let extLaw := fun (n : ℕ) (E : ℝ) => (Sites.law ν n).map (fun v => plainRatio E n v 0)
  let extProb (n : ℕ) (E : ℝ) : IsProbabilityMeasure (extLaw n E) :=
    inferInstanceAs (IsProbabilityMeasure ((Sites.law ν n).map fun v => plainRatio E n v 0))
  let G := fun (E : ℝ) (n : ℕ) =>
    ∫⁻ u, ∫⁻ v, ratioPath E (exteriorDensity E (siteDensity W) (extLaw x.val E)) n v u
      ∂Sites.law ν n ∂(extLaw y.rev.val E)
  calc
    (∫⁻ w, Q w ∂μ) = ∫⁻ w, ∫⁻ v, Q (Function.update w x v) ∂ν ∂μ :=
      Sites.lintegral_resample ν x Q hmQ
    _ ≤ ∫⁻ w, ∫⁻ E in I, F w E ∂volume ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [boxLaw_ae_all_sites_abs_le hW L] with w hw
      exact repository_box_ratioPath w x y hxy.le W (fun j _ => hw j)
    _ = ∫⁻ E in I, ∫⁻ w, F w E ∂μ := lintegral_lintegral_swap hmF.aemeasurable
    _ = ∫⁻ E in I, G E d := by
      apply lintegral_congr
      intro E
      have ha := independent_segment_average ν x y hxy.le E (siteDensity_measurable W)
        (fun v => plainRatio E x.val v 0) (fun v => plainRatio E y.rev.val v 0)
        (plainRatio_fixed_measurable E _) (plainRatio_fixed_measurable E _)
      simpa only [split_segments] using ha
    _ = ∫⁻ E in I, G E (d-1+1) := by rw [hd]
    _ ≤ _ := finite_gap_energy_bound (extLaw x.val) (extLaw y.rev.val) W hW (d-1)

/-- The one-particle input of the repository, for every strictly positive box width. -/
theorem weakBox_dynamicalLocalization (W : ℝ) (hW : 0 < W) :
    letI := isProbabilityMeasure_boxLaw hW
    DynamicalLocalization (boxLaw W) :=
  box_dynamicalLocalization_of_ordered_bound W hW (weakBox_ordered_correlator W hW)

/-- Uniform exponential estimate for the physical propagator. The constants
depend on W alone. The supremum over real times precedes the disorder integral. -/
theorem weakBox_timeSup_exp (W : ℝ) (hW : 0 < W) (L : ℕ) (x y : Fin L) :
    letI := isProbabilityMeasure_boxLaw hW
    (∫ ω, timeSup (fun i : Fin L => ω i.val) x y ∂(disorderLaw (boxLaw W))) ≤
      amplitudePrefactor W * Real.exp (-decayExponent W * Nat.dist x.val y.val) := by
  let := isProbabilityMeasure_boxLaw hW
  rw [← decayRatio_pow W hW]
  exact box_timeSup_of_ordered_bound W hW (weakBox_ordered_correlator W hW) L x y

end Anderson
