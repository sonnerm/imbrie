import imbrie.ext.bounded_mbl.ClearPathMoment

/-! # Ratio tests and probability for an untested root -/

open MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace BoundedMBL.Multiscale

/-- Test the actual numerator against the scaled gap. A zero numerator passes
at a zero gap, while a nonzero numerator at the same gap is rejected. -/
def ratioPass (v δ cap : ℝ) : Bool := decide (|v| ≤ cap*|δ|)

@[simp] theorem ratioPass_eq_true {v δ cap : ℝ} :
    ratioPass v δ cap = true ↔ |v| ≤ cap*|δ| := by simp [ratioPass]

@[simp] theorem ratioPass_gap_zero (v cap : ℝ) : ratioPass v 0 cap = true ↔ v=0 := by
  simp [ratioPass,abs_nonpos_iff]

theorem ratioPass_iff_div {v δ cap : ℝ} (hδ : δ≠0) :
    ratioPass v δ cap = true ↔ |v|/|δ| ≤ cap := by
  rw [ratioPass_eq_true,div_le_iff₀ (abs_pos.mpr hδ)]

theorem ratioPass_pow {v δ cap : ℝ} (hcap : 0≤cap) (h : ratioPass v δ cap=true) (k : ℕ) :
    (|v|/|δ|)^k ≤ cap^k := by
  apply pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (abs_nonneg _))
  by_cases hδ : δ=0
  · simpa [hδ] using hcap
  · exact (ratioPass_iff_div hδ).mp h

theorem ratioPass_measurable {Ω : Type*} [MeasurableSpace Ω] {v δ : Ω → ℝ}
    (mv : Measurable v) (md : Measurable δ) (cap : ℝ) :
    MeasurableSet {ω | ratioPass (v ω) (δ ω) cap=true} := by
  have meas : Measurable fun ω => cap*|δ ω| := md.abs.const_mul cap
  simpa only [ratioPass_eq_true] using measurableSet_le mv.abs meas

/-- The ordinary fractional power of the ratio. The zero-gap rejection is
kept separate from this readout because real division is totalized. -/
def ratioMoment (σ v δ : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((|v|/|δ|)^σ)

private theorem ratioMoment_le {σ v δ cap : ℝ} (hs : 0≤σ) (hcap : 0≤cap)
    (pass : ratioPass v δ cap=true) : ratioMoment σ v δ ≤ ENNReal.ofReal (cap^σ) := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (abs_nonneg _)) _ hs
  by_cases hδ : δ=0
  · simpa [hδ] using hcap
  · exact (ratioPass_iff_div hδ).mp pass

/-- A fresh root is tested by Markov. Its nonzero numerator at an exact pole
has its own probability term. The envelope is used only away from the pole. -/
theorem ratio_failure_markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Set Ω) (v δ : Ω → ℝ) {cap σ : ℝ} (hc : 0<cap) (hs : 0<σ)
    (Y : Ω → ℝ≥0∞) (mY : Measurable Y)
    (bound : ∀ᵐ ω ∂μ, ω ∈ A → δ ω ≠ 0 → ratioMoment σ (v ω) (δ ω) ≤ Y ω) :
    μ {ω | ω∈A ∧ ratioPass (v ω) (δ ω) cap=false} ≤
      μ {ω | ω∈A ∧ δ ω=0 ∧ v ω≠0} + (∫⁻ ω, Y ω ∂μ)/ENNReal.ofReal (cap^σ) := by
  let poles := {ω | ω∈A ∧ δ ω=0 ∧ v ω≠0}
  let tail := {ω | ENNReal.ofReal (cap^σ)≤Y ω}
  have sub : ∀ᵐ ω ∂μ, ω∈{ω | ω∈A ∧ ratioPass (v ω) (δ ω) cap=false} → ω∈poles ∪ tail := by
    filter_upwards [bound] with ω hω
    rintro ⟨inA,fail⟩
    by_cases hd : δ ω=0
    · exact Or.inl ⟨inA,hd,fun hv => by simp [ratioPass,hd,hv] at fail⟩
    · right
      have lt : cap < |v ω|/|δ ω| := lt_of_not_ge fun le => by
        have h := (ratioPass_iff_div hd).mpr le
        rw [h] at fail
        contradiction
      exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hc.le lt.le hs.le)).trans (hω inA hd)
  have mass : μ tail ≤ (∫⁻ ω, Y ω ∂μ)/ENNReal.ofReal (cap^σ) := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl _) (Or.inl ENNReal.ofReal_ne_top)).mpr
    · rw [mul_comm]
      exact mul_meas_ge_le_lintegral mY _
    · exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc _)).ne'
  exact (measure_mono_ae sub).trans ((measure_union_le ..).trans (add_le_add le_rfl mass))

/-- Correlations between histories do not affect the finite menu bound.
The moment is taken on each whole history before the estimates are summed. -/
theorem ratio_failure_markov_of_histories {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (A : Set Ω) (v δ : Ω → ℝ) {cap σ : ℝ}
    (hc : 0<cap) (hs : 0<σ) (hs1 : σ≤1) (X : ι → Ω → ℝ≥0∞) (M : ι → ℝ≥0∞)
    (meas : ∀ a, Measurable (X a))
    (domination : ∀ᵐ ω ∂μ, ω∈A → δ ω≠0 → ENNReal.ofReal (|v ω|/|δ ω|) ≤ ∑ a,X a ω)
    (moment : ∀ a, (∫⁻ ω, (X a ω)^σ ∂μ)≤M a) :
    μ {ω | ω∈A ∧ ratioPass (v ω) (δ ω) cap=false} ≤
      μ {ω | ω∈A ∧ δ ω=0 ∧ v ω≠0} + (∑ a,M a)/ENNReal.ofReal (cap^σ) := by
  let Y (ω : Ω) := ∑ a,(X a ω)^σ
  have mx (a : ι) : Measurable (fun ω => (X a ω)^σ) := (meas a).pow_const σ
  have my : Measurable Y := Finset.measurable_sum _ fun a _ => mx a
  have each (ω : Ω) (s : Finset ι) : (∑ a ∈ s,X a ω)^σ ≤ ∑ a ∈ s,(X a ω)^σ := by
    induction s using Finset.induction with
    | empty => simp [hs]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha,Finset.sum_insert ha]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hs.le hs1).trans (add_le_add le_rfl ih)
  have envelope : ∀ᵐ ω ∂μ, ω∈A → δ ω≠0 → ratioMoment σ (v ω) (δ ω) ≤ Y ω := by
    filter_upwards [domination] with ω hω
    intro hA hd
    rw [ratioMoment,← ENNReal.ofReal_rpow_of_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _)) hs.le]
    exact (ENNReal.rpow_le_rpow (hω hA hd) hs.le).trans (each ω Finset.univ)
  refine (ratio_failure_markov μ A v δ hc hs Y my envelope).trans (add_le_add le_rfl ?_)
  apply ENNReal.div_le_div_right
  dsimp only [Y]
  rw [lintegral_finsetSum _ (fun a _ => mx a)]
  exact Finset.sum_le_sum fun a _ => moment a

/-- At `ρ=j^(1-a)`, the fresh factor gives `j^(a*σ)` per unit of degree. -/
theorem fresh_ratio_gain {j a σ : ℝ} (hj : 0<j) : ((j/j^(1-a))^σ)=j^(a*σ) := by
  have eq : j/j^(1-a)=j^a := calc
    _ = j^(1:ℝ)/j^(1-a) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_sub hj]; congr 1; ring
  rw [eq, ← Real.rpow_mul hj.le]

private theorem ratioMoment_mul (σ v δ : ℝ) : ratioMoment σ v δ =
    ENNReal.ofReal (|v|^σ)*ENNReal.ofReal ((|δ|⁻¹)^σ) := by
  rw [ratioMoment,div_eq_mul_inv,Real.mul_rpow (abs_nonneg _) (inv_nonneg.mpr (abs_nonneg _)),
    ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]

private theorem degreeMoment {x : ℝ} (hx : 0≤x) (σ : ℝ) (n : ℕ) :
    ENNReal.ofReal ((x^n)^σ) = (ENNReal.ofReal (x^σ))^n := by
  rw [← Real.rpow_natCast_mul hx,mul_comm,Real.rpow_mul_natCast hx,ENNReal.ofReal_pow (Real.rpow_nonneg hx _)]

/-- A path leading to a fresh root test has two different kinds of weights.
A previously paid visit contributes its actual passing ratio. An untested
visit contributes a numerator with its own hopping power and an inverse gap
under the fresh moment estimate. The last fresh factor is the root gap. -/
theorem ratio_path_failure {Ω κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Set Ω) (old : Finset κ) (n : ℕ) (oldDegree : κ → ℕ) (freshDegree : Fin (n+1) → ℕ)
    (v : Ω → ℝ) (oldNumerator oldGap : κ → Ω → ℝ) (freshNumerator freshGap : Fin (n+1) → Ω → ℝ)
    {ρ j σ : ℝ} (hρ : 0<ρ) (hj : 0≤j) (hs : 0<σ) (M : ℝ≥0∞)
    (meas : ∀ a, Measurable (freshGap a))
    (passed : ∀ᵐ ω ∂μ, ω ∈ A → ∀ a ∈ old, ratioPass (oldNumerator a ω) (oldGap a ω) (ρ^oldDegree a)=true)
    (numerator : ∀ᵐ ω ∂μ, ω ∈ A → ∀ a, |freshNumerator a ω| ≤ j^freshDegree a)
    (domination : ∀ᵐ ω ∂μ, ω ∈ A → freshGap (Fin.last n) ω≠0 →
      ratioMoment σ (v ω) (freshGap (Fin.last n) ω) ≤
        (∏ a ∈ old, ratioMoment σ (oldNumerator a ω) (oldGap a ω))*
        (∏ a, ratioMoment σ (freshNumerator a ω) (freshGap a ω)))
    (freshMoment : (∫⁻ ω, ∏ a, ENNReal.ofReal ((|freshGap a ω|⁻¹)^σ) ∂μ) ≤ M) :
    let δ := freshGap (Fin.last n)
    let D := (∑ a ∈ old,oldDegree a)+(∑ a,freshDegree a)
    μ {ω | ω∈A ∧ ratioPass (v ω) (δ ω) (ρ^D)=false} ≤
      μ {ω | ω∈A ∧ δ ω=0 ∧ v ω≠0} + (ENNReal.ofReal ((j/ρ)^σ))^(∑ a,freshDegree a)*M := by
  intro δ D
  let r := ENNReal.ofReal (ρ^σ)
  let q := ENNReal.ofReal ((j/ρ)^σ)
  let m := ∑ a, freshDegree a
  let X (ω : Ω) := ∏ a, ENNReal.ofReal ((|freshGap a ω|⁻¹)^σ)
  let Y (ω : Ω) := r^D*(q^m*X ω)
  have mx : Measurable X := Finset.measurable_prod _ fun a _ => (((meas a).abs.inv).pow_const σ).ennreal_ofReal
  have my : Measurable Y := (mx.const_mul (q^m)).const_mul (r^D)
  have rpos : r^D≠0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hρ _)).ne'
  have rtop : r^D≠⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have jq : ENNReal.ofReal (j^σ)=r*q := by
    dsimp [r,q]
    rw [← ENNReal.ofReal_mul (by positivity),← Real.mul_rpow hρ.le (div_nonneg hj hρ.le)]
    congr 2
    field_simp
  have envelope : ∀ᵐ ω ∂μ, ω∈A → δ ω≠0 → ratioMoment σ (v ω) (δ ω) ≤ Y ω := by
    filter_upwards [passed,numerator,domination] with ω past num dom
    intro hA hδ
    have prev : (∏ a ∈ old, ratioMoment σ (oldNumerator a ω) (oldGap a ω)) ≤ r^(∑ a ∈ old,oldDegree a) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_le_prod
      intro a ha
      exact (ratioMoment_le hs.le (pow_nonneg hρ.le _) (past hA a ha)).trans_eq (degreeMoment hρ.le _ _)
    have new : (∏ a, ratioMoment σ (freshNumerator a ω) (freshGap a ω)) ≤ (r*q)^m*X ω := by
      dsimp only [m,X]
      rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod
      intro a _
      rw [ratioMoment_mul]
      apply mul_le_mul_left
      exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (num hA a) hs.le)).trans_eq
        ((degreeMoment hj _ _).trans (by rw [jq]))
    refine (dom hA hδ).trans ((mul_le_mul' prev new).trans_eq ?_)
    dsimp only [Y,D,m]
    rw [pow_add,mul_pow]
    ring
  refine (ratio_failure_markov μ A v δ (pow_pos hρ _) hs Y my envelope).trans ?_
  apply add_le_add le_rfl
  rw [degreeMoment hρ.le,show ENNReal.ofReal (ρ^σ)=r from rfl]
  have integ : (∫⁻ ω, Y ω ∂μ) ≤ r^D*(q^m*M) := by
    dsimp only [Y]
    rw [lintegral_const_mul _ (mx.const_mul _),lintegral_const_mul _ mx]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl freshMoment)
  exact (ENNReal.div_le_iff rpos rtop).mpr (integ.trans_eq (mul_comm _ _))

end BoundedMBL.Multiscale
