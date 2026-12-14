import imbrie.ext.bounded_mbl.ResonantHull
import imbrie.ext.bounded_mbl.Basic
import imbrie.ext.weak_link.Eigen

/-! # Joint LLA estimates for disjoint physical boxes and their collar histories -/

open MBL MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section
namespace BoundedMBL

theorem measurable_boxEig (J Δ : ℝ) (o m : ℕ) (k : Config m) :
    Measurable (fun ω => boxEig J Δ ω o m k) := by
  have hm (s t : Config m) : Measurable fun ω => boxHam J Δ ω o m s t := by
    unfold boxHam chainHam
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.measurable_sum _ fun i _ =>
      ((Complex.measurable_ofReal.comp (measurable_pi_apply _)).mul measurable_const).add measurable_const
  exact WeakLink.measurable_eigenvalues (fun ω => boxHam J Δ ω o m)
    (fun ω => boxHam_isHermitian J Δ ω o m) hm k

theorem measurable_not_boxSep (J Δ δ : ℝ) (o m : ℕ) :
    MeasurableSet {ω : Disorder | ¬ BoxSep J Δ ω o m δ} := by
  have he := measurable_boxEig J Δ o m
  apply MeasurableSet.compl (s := {ω | BoxSep J Δ ω o m δ})
  unfold BoxSep
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const ((he u).sub (he v)).abs

private def pad {m : ℕ} (x : Fin m → ℝ) : Disorder :=
  fun j => if hj : j < m then x ⟨j,hj⟩ else 0

private theorem measurable_pad {m : ℕ} : Measurable (@pad m) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases hj : j < m
  · simpa only [pad, hj, ↓reduceDIte] using (measurable_pi_apply (⟨j,hj⟩ : Fin m) (X := fun _ => ℝ))
  · simp only [pad, hj, ↓reduceDIte]; exact measurable_const

private theorem boxSep_pad (J Δ δ : ℝ) (ω : Disorder) (o m : ℕ) :
    BoxSep J Δ (pad (fun j : Fin m => ω (o+j))) 0 m δ ↔ BoxSep J Δ ω o m δ := by
  have he : boxHam J Δ (pad (fun j : Fin m => ω (o+j))) 0 m = boxHam J Δ ω o m := by
    simp [boxHam, chainHam, pad]
  unfold BoxSep boxEig
  simp_rw [he]

theorem disjoint_interval_fields {ι : Type*} (o m : ι → ℕ)
    (disj : Function.Injective (fun p : (i : ι) × Fin (m i) => o p.1 + p.2.val)) :
    iIndepFun (fun (i : ι) (ω : Disorder) (j : Fin (m i)) => ω (o i+j)) law := by
  let X (i : ι) (ω : Disorder) (j : Fin (m i)) := ω (o i + j)
  have hm (i : ι) : Measurable (X i) := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hind : iIndepFun X law := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
    let flat := fun (ω : Disorder) (p : (i : ι) × Fin (m i)) => ω (o p.1+p.2.val)
    have hflat : law.map flat = Measure.infinitePi (fun _ => WeakLink.unif) :=
      Measure.map_infinitePi_infinitePi_of_inj disj
    have hsingle (i : ι) : law.map (X i) = Measure.infinitePi (fun _ => WeakLink.unif) :=
      Measure.map_infinitePi_infinitePi_of_inj (fun j k h => Fin.ext (Nat.add_left_cancel h))
    simp_rw [hsingle]
    change law.map ((MeasurableEquiv.piCurry (fun i (_ : Fin (m i)) => ℝ)) ∘ flat) = _
    have mf : Measurable flat := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    rw [← Measure.map_map (MeasurableEquiv.piCurry (fun i (_ : Fin (m i)) => ℝ)).measurable mf, hflat]
    exact Measure.infinitePi_map_piCurry (fun _ _ => WeakLink.unif)
  exact hind

/-- The physical gap failures of a prescribed collection of disjoint intervals
have product probability. Intervals may have different lengths and thresholds. -/
theorem law_disjoint_box_failures {ι : Type*} (o m : ι → ℕ)
    (disj : Function.Injective (fun p : (i : ι) × Fin (m i) => o p.1 + p.2.val))
    (J Δ : ℝ) (δ : ι → ℝ) (s : Finset ι) :
    law {ω | ∀ i ∈ s, ¬ BoxSep J Δ ω (o i) (m i) (δ i)} =
      ∏ i ∈ s, law {ω | ¬ BoxSep J Δ ω (o i) (m i) (δ i)} := by
  have hind := disjoint_interval_fields o m disj
  rw [Set.ofPred_forall]
  simp_rw [Set.ofPred_forall]
  apply hind.meas_biInter
  intro i _
  refine ⟨pad ⁻¹' {ω | ¬ BoxSep J Δ ω 0 (m i) (δ i)},
    (measurable_not_boxSep ..).preimage measurable_pad, ?_⟩
  ext ω
  exact not_congr (boxSep_pad J Δ (δ i) ω (o i) (m i))

/-- Multiply the LLA bounds only for boxes whose physical fields are disjoint. -/
theorem LLA.law_disjoint_box_failures_le {J Δ ν C : ℝ} (h : LLA J Δ ν C) {ι : Type*}
    (o m : ι → ℕ) (disj : Function.Injective (fun p : (i : ι) × Fin (m i) => o p.1+p.2.val))
    (δ : ι → ℝ) (s : Finset ι) (hδ : ∀ i ∈ s, 0 < δ i) :
    law {ω | ∀ i ∈ s, ¬ BoxSep J Δ ω (o i) (m i) (δ i)} ≤
      ∏ i ∈ s, ENNReal.ofReal ((δ i)^ν * C^(m i)) := by
  rw [law_disjoint_box_failures o m disj]
  exact Finset.prod_le_prod fun i hi => h _ _ _ (hδ i hi)

/-- On a fixed grid of `m`-site boxes, mark the boxes which fail the physical
LLA gap test. Span and position in this conclusion are measured in grid boxes. -/
theorem LLA.law_largeGapHull_le {J Δ ν C δ κ : ℝ} (h : LLA J Δ ν C) {m : ℕ}
    (hm : 0 < m) (hδ : 0 < δ) (hsmall : δ^ν * C^m ≤ 1/64) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (i s : ℕ) :
    law (BondHistory.largeHull (fun S => {ω | ∀ j ∈ S, ¬ BoxSep J Δ ω (m*j) m δ}) κ i s) ≤
      (2 : ℝ≥0∞)⁻¹ ^ ⌈(s : ℝ)^collarExponent κ⌉₊ := by
  have disj : Function.Injective (fun p : (_ : ℕ) × Fin m => m*p.1+p.2.val) := by
    rintro ⟨j,a⟩ ⟨k,b⟩ he
    change m*j+a.val = m*k+b.val at he
    have hk := congrArg (fun x => x / m) he
    simp only [Nat.mul_add_div hm, Nat.div_eq_of_lt a.isLt, Nat.div_eq_of_lt b.isLt, Nat.add_zero] at hk
    subst k
    have hab : a = b := Fin.ext (Nat.add_left_cancel he)
    subst b
    rfl
  apply BondHistory.law_largeHull_le (q := ENNReal.ofReal (δ^ν * C^m)) _ (ENNReal.ofReal_le_ofReal hsmall)
    hκ hκ1
  intro S
  simpa using h.law_disjoint_box_failures_le (fun j => m*j) (fun _ => m) disj (fun _ => δ) S
    (fun _ _ => hδ)

end BoundedMBL
