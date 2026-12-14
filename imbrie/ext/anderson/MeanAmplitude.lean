import imbrie.ext.anderson.OrbitalDecay
import imbrie.ext.anderson.Dephasing
import imbrie.ext.anderson.MeasurableSpectrum
import imbrie.ext.anderson.Ensemble

/-! Passing from the overlap of one-particle modes to the expected absolute
amplitude of the eigenvector assigned to a prescribed site. -/

noncomputable section
open MeasureTheory Finset
namespace Anderson

variable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}

theorem measurable_orbitalLabel (p : Ω → OrbitalMass L)
    (hm : ∀ k x, Measurable (fun ω => (p ω).weight k x)) (i : Fin L) :
    Measurable (fun ω => (p ω).labeling i) := by
  have hmed (k : Fin L) : Measurable (fun ω => (p ω).median k) := by
    apply measurable_of_Iic
    intro c
    change MeasurableSet {ω | (p ω).median k ≤ c}
    simp only [OrbitalMass.median_le_iff]
    exact measurableSet_le measurable_const (Finset.measurable_fun_sum _ (fun x _ => hm k x))
  exact (measurable_of_finite (fun m : Fin L → Fin L => Tuple.sort m i)).comp
    (measurable_pi_iff.mpr hmed)

private theorem measurable_ranked_weight (p : Ω → OrbitalMass L)
    (hm : ∀ k x, Measurable (fun ω => (p ω).weight k x)) (i x : Fin L) :
    Measurable (fun ω => (p ω).weight ((p ω).labeling i) x) := by
  have hf (k : Fin L) : Measurable (fun ω => if (p ω).labeling i = k then
      (p ω).weight k x else 0) := (hm k x).ite
        (measurableSet_eq_fun (measurable_orbitalLabel p hm i) measurable_const) measurable_const
  simpa using Finset.measurable_fun_sum univ (fun k _ => hf k)

private theorem integrable_overlap (μ : Measure Ω) [IsFiniteMeasure μ] (p : Ω → OrbitalMass L)
    (hm : ∀ k x, Measurable (fun ω => (p ω).weight k x)) (x y : Fin L) :
    Integrable (fun ω => (p ω).overlap x y) μ := by
  apply integrable_finsetSum
  intro k _
  apply (integrable_const (1 : ℝ)).mono' ((hm k x).mul (hm k y)).aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_of_nonneg (mul_nonneg ((p ω).nonneg k x) ((p ω).nonneg k y))]
  calc
    _ ≤ 1 * (p ω).weight k y := mul_le_mul_of_nonneg_right ((p ω).weight_le_one k x) ((p ω).nonneg k y)
    _ ≤ 1 := by simpa using (p ω).weight_le_one k y

/-- A rectangular estimate on the expected orbital overlap bounds the mean
absolute amplitude of the mode assigned to a prescribed site. -/
theorem mean_abs_of_gap_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω → Fin L → ℝ) (hv : Measurable v) (U : ℕ → ℝ)
    (hD : GapSumBound (fun x y => ∫ ω, (weightsOfBasis (eigenbasis (v ω))).overlap x y ∂μ) U)
    (i x : Fin L) :
    (∫ ω, |labeledBasis (v ω) x i| ∂μ) ≤ Real.sqrt (4 * U (Nat.dist i.val x.val / 2)) := by
  let p := fun ω => weightsOfBasis (eigenbasis (v ω))
  have hm (k x : Fin L) : Measurable (fun ω => (p ω).weight k x) :=
    (measurable_eigenbasis_weight k x).comp hv
  have hr (j y : Fin L) := measurable_ranked_weight p hm j y
  have hw (j y : Fin L) : Integrable (fun ω => (p ω).weight ((p ω).labeling j) y) μ := by
    apply (integrable_const (1 : ℝ)).mono' (hr j y).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg ((p ω).nonneg _ y)]
    exact (p ω).weight_le_one _ y
  let f := fun ω => |labeledBasis (v ω) x i|
  have hs (ω) : f ω ^ 2 = (p ω).weight ((p ω).labeling i) x := by
    exact sq_abs _
  have hf : Measurable f := by
    have he : f = fun ω => Real.sqrt ((p ω).weight ((p ω).labeling i) x) := by
      funext ω
      rw [← hs, Real.sqrt_sq (abs_nonneg _)]
    rw [he]
    exact (hr i x).sqrt
  have hLp : MemLp f 2 μ := by
    apply MemLp.of_bound hf.aestronglyMeasurable 1
    filter_upwards with ω
    have hsq := (p ω).weight_le_one ((p ω).labeling i) x
    rw [← hs] at hsq
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    nlinarith [sq_nonneg (f ω - 1)]
  have hvar := ProbabilityTheory.variance_nonneg f μ
  rw [ProbabilityTheory.variance_eq_sub hLp] at hvar
  have hh := ranked_weight_of_gap_bound μ p U (integrable_overlap μ p hm) hw hD i x
  apply Real.le_sqrt_of_sq_le
  exact (sub_nonneg.mp hvar).trans (by simpa only [Pi.pow_apply, hs] using hh)

/-- The absolute value removes all eigenvector sign choices. The only
localization input here is the expected overlap bound for the original basis. -/
theorem mean_abs_labeledBasis (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω → Fin L → ℝ) (hv : Measurable v)
    {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) (hq' : q < 1)
    (hD : ∀ x y, (∫ ω, (weightsOfBasis (eigenbasis (v ω))).overlap x y ∂μ) ≤
      A * q^Nat.dist x.val y.val) (i x : Fin L) :
    (∫ ω, |labeledBasis (v ω) x i| ∂μ) ≤
      Real.sqrt (4 * A * q^(Nat.dist i.val x.val / 2) * ((1-q)⁻¹)^2) := by
  simpa only [mul_assoc] using mean_abs_of_gap_bound μ v hv _
    (sum_across_gap _ hA hq hq' hD) i x

/-- Specialization to the i.i.d. chain. Both the assumed and the derived estimates
use the same constants at every length and site. -/
theorem iid_mean_abs_labeledBasis (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) (hq' : q < 1)
    (hD : ∀ L (x y : Fin L),
      (∫ ω, (weightsOfBasis (eigenbasis (fun i : Fin L => ω i.val))).overlap x y ∂(disorderLaw ν)) ≤
        A * q^Nat.dist x.val y.val) (L : ℕ) (i x : Fin L) :
    (∫ ω, |labeledBasis (fun j : Fin L => ω j.val) x i| ∂(disorderLaw ν)) ≤
      Real.sqrt (4 * A * q^(Nat.dist i.val x.val / 2) * ((1-q)⁻¹)^2) :=
  mean_abs_labeledBasis (disorderLaw ν) _ (measurable_pi_iff.mpr fun j => measurable_pi_apply j.val)
    hA hq hq' (hD L) i x

/-- The one-particle input can be given in its dynamical form, as an expectation
of the actual time supremum. Dephasing supplies the overlap bound inside Lean. -/
theorem iid_mean_abs_of_dynamical_localization (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) (hq' : q < 1)
    (dyn : ∀ L (x y : Fin L),
      (∫ ω, timeSup (fun i : Fin L => ω i.val) x y ∂(disorderLaw ν)) ≤
        A * q^Nat.dist x.val y.val) (L : ℕ) (i x : Fin L) :
    (∫ ω, |labeledBasis (fun j : Fin L => ω j.val) x i| ∂(disorderLaw ν)) ≤
      Real.sqrt (4 * A * q^(Nat.dist i.val x.val / 2) * ((1-q)⁻¹)^2) := by
  apply iid_mean_abs_labeledBasis ν hA hq hq' _ L i x
  intro n a b
  let pot (ω : Disorder) (j : Fin n) := ω j.val
  have hm : Measurable pot := measurable_pi_iff.mpr (fun j => measurable_pi_apply j.val)
  have hs : Integrable (fun ω => timeSup (pot ω) a b) (disorderLaw ν) := by
    apply (integrable_const (1 : ℝ)).mono' (((measurable_timeSup a b).comp hm).aestronglyMeasurable)
    filter_upwards with ω
    have hn := ((weightsOfBasis (eigenbasis (pot ω))).overlap_nonneg a b).trans
      (overlap_le_timeSup (pot ω) a b)
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hn] using timeSup_le_one (pot ω) a b
  have ho := integrable_overlap (disorderLaw ν) (fun ω => weightsOfBasis (eigenbasis (pot ω)))
    (fun k j => (measurable_eigenbasis_weight k j).comp hm) a b
  exact (integral_mono ho hs (fun ω => overlap_le_timeSup (pot ω) a b)).trans (dyn n a b)

end Anderson
