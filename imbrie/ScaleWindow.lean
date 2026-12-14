import imbrie.QuadraticWindow
import imbrie.ScaleClass

/-! # A single dressed denominator at any attained scale -/

open MBL MeasureTheory
open scoped ENNReal

noncomputable section
namespace ImbrieModel

/-- A uniform estimate on the fibers of one field coordinate transfers to the
full law. The other fields and both other disorder streams are spectators. -/
theorem law_le_of_field_fibers (P : DisorderLaw) (j : ℤ)
    (A : Set Disorder) (mA : MeasurableSet A) (bound : ℝ≥0∞)
    (fiber : ∀ ω : Disorder,
      P.marginal (j, 0) {x | (Function.update ω.1 j x, ω.2) ∈ A} ≤ bound) :
    law P A ≤ bound := by
  let η := (streamLaw P 1).prod (streamLaw P 2)
  change ((streamLaw P 0).prod η) A ≤ bound
  rw [Measure.prod_apply_symm mA]
  refine (lintegral_mono (g := fun _ => bound) ?_).trans_eq (by simp [η])
  intro z
  let B := (fun h : Stream => (h,z)) ⁻¹' A
  have mB : MeasurableSet B := mA.preimage (measurable_id.prodMk measurable_const)
  let update := fun p : Stream × ℝ => Function.update p.1 j p.2
  have resample :
      ((streamLaw P 0).prod (P.marginal (j,0))).map update = streamLaw P 0 :=
    map_update_field (fun n => P.marginal (n,0)) j
  change streamLaw P 0 B ≤ bound
  rw [← resample, Measure.map_apply measurable_update' mB, Measure.prod_apply (mB.preimage measurable_update')]
  exact (lintegral_mono (g := fun _ => bound) fun h => fiber (h,z)).trans_eq (by simp)

namespace Multiscale

variable {L : ℕ}

private theorem bareEnergy_vary_sub (ω : Disorder) (o : ℤ) (s : Config L) (i : Fin L) (x y : ℝ) :
    bareEnergy (vary ω (o + (i.val : ℤ)) x) o s -
      bareEnergy (vary ω (o + (i.val : ℤ)) y) o s = (x-y)*spinSign (s i) := by
  simp only [bareEnergy, vary, bond, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, field]
  rw [Finset.sum_eq_single i]
  · simp [sub_mul]
  · intro j _ h
    have ne : o + (j.val : ℤ) ≠ o + (i.val : ℤ) := by
      intro eq
      apply h
      apply Fin.ext
      omega
    simp [Function.update_of_ne ne]
  · simp

/-- The field secant of a dressed gap has slope at least one between
any two clear values, including values in different clear components. -/
theorem GapResponse.lower_secant {o : ℤ} {paid : Disorder → BoundedMBL.Multiscale.Hulls L}
    {energy : Disorder → Config L → ℝ} {η : ℝ} (response : GapResponse o paid energy η)
    (slope : η ≤ 1) (ω : Disorder) (s u : Config L) (i : Fin L) (hit : s i ≠ u i)
    (x y : ℝ) (hx : Clear (paid (vary ω (o + (i.val : ℤ)) x)) i)
    (hy : Clear (paid (vary ω (o + (i.val : ℤ)) y)) i) :
    let atH := vary ω (o + (i.val : ℤ))
    |x-y| ≤ |(energy (atH x) s - energy (atH x) u) -
      (energy (atH y) s - energy (atH y) u)| := by
  let atH := vary ω (o + (i.val : ℤ))
  let E (v : ℝ) := energy (atH v) s - energy (atH v) u
  let B (v : ℝ) := bareEnergy (atH v) o s - bareEnergy (atH v) o u
  have corr : |(E x - B x) - (E y - B y)| ≤ |x-y| :=
    ((response ω s u i hit x y hx hy).trans (mul_le_mul_of_nonneg_right slope (abs_nonneg _))).trans_eq (one_mul _)
  have sign : |spinSign (s i) - spinSign (u i)| = 2 := by
    revert hit
    generalize s i = a
    generalize u i = b
    fin_cases a <;> fin_cases b <;> norm_num [spinSign]
  have bare : |B x - B y| = 2 * |x-y| := by
    have eq : B x - B y = (x-y)*(spinSign (s i) - spinSign (u i)) := by
      dsimp only [B, atH]
      rw [mul_sub]
      linarith only [bareEnergy_vary_sub ω o s i x y, bareEnergy_vary_sub ω o u i x y]
    rw [eq, abs_mul, sign, mul_comm]
  have split : B x - B y = (E x - E y) - ((E x - B x) - (E y - B y)) := by ring
  have tri := abs_sub (E x - E y) ((E x - B x) - (E y - B y))
  rw [← split, bare] at tri
  change |x-y| ≤ |E x - E y|
  linarith only [corr, tri]

/-- A single clear field prices a window for any measurable energy with a
uniform clear-field response bound. -/
theorem GapResponse.law_clear_window {o : ℤ} {paid : Disorder → BoundedMBL.Multiscale.Hulls L}
    {energy : Disorder → Config L → ℝ} {η : ℝ} (response : GapResponse o paid energy η)
    (slope : η ≤ 1) (P : DisorderLaw) (meas : ∀ s, Measurable fun ω => energy ω s)
    (s u : Config L) (i : Fin L) (hit : s i ≠ u i)
    (clear : MeasurableSet {ω | Clear (paid ω) i}) (center δ : ℝ) :
    law P {ω | Clear (paid ω) i ∧ |energy ω s - energy ω u - center| ≤ δ}
      ≤ (2 * (P.densityBound : ℝ≥0∞)) * ENNReal.ofReal δ := by
  let j := o + (i.val : ℤ)
  let A := {ω | Clear (paid ω) i ∧ |energy ω s - energy ω u - center| ≤ δ}
  have mA : MeasurableSet A := clear.inter (measurableSet_le
    (((meas s).sub (meas u)).sub_const center).abs measurable_const)
  refine law_le_of_field_fibers P j A mA _ (fun ω => ?_)
  let F := {v : ℝ | vary ω j v ∈ A}
  change P.marginal (j, 0) F ≤ _
  refine ((marginal_le_uniform P (j,0)) F).trans ?_
  rw [Measure.smul_apply, smul_eq_mul]
  apply mul_le_mul_right
  apply BoundedMBL.unif_le_of_diameter
  intro x hx y hy
  change Clear (paid (vary ω j x)) i ∧
    |energy (vary ω j x) s - energy (vary ω j x) u - center| ≤ δ at hx
  change Clear (paid (vary ω j y)) i ∧
    |energy (vary ω j y) s - energy (vary ω j y) u - center| ≤ δ at hy
  have sec := response.lower_secant slope ω s u i hit x y hx.1 hy.1
  dsimp only at sec
  obtain ⟨ax,bx⟩ := abs_le.mp hx.2
  obtain ⟨ay,by'⟩ := abs_le.mp hy.2
  exact sec.trans (abs_le.mpr ⟨by linarith only [ax,by'], by linarith only [bx,ay]⟩)

/-- A fixed transition has a linear single-window price at an attained
scale, restricted to samples on which its chosen pivot stays clear. -/
theorem ScaleClass.law_clear_closed_gap_window_le {P γ t} {p : Prices t} {o L k}
    (scale : ScaleClass P γ t p o L k) (s u : Config L) (i : Fin L) (hit : s i ≠ u i)
    (clear : MeasurableSet {ω | Clear (scale.paid ω) i}) (center δ : ℝ) :
    law P {ω | Clear (scale.paid ω) i ∧ |scale.energy ω s - scale.energy ω u - center| ≤ δ}
      ≤ (2 * (P.densityBound : ℝ≥0∞)) * ENNReal.ofReal δ :=
  scale.response.law_clear_window (p.slope_small k) P scale.measurable_energy s u i hit clear center δ

theorem ScaleClass.law_clear_gap_window_le {P γ t} {p : Prices t} {o L k}
    (scale : ScaleClass P γ t p o L k) (s u : Config L) (i : Fin L) (hit : s i ≠ u i)
    (clear : MeasurableSet {ω | Clear (scale.paid ω) i}) (center δ : ℝ) :
    law P {ω | Clear (scale.paid ω) i ∧ |scale.energy ω s - scale.energy ω u - center| < δ}
      ≤ (2 * (P.densityBound : ℝ≥0∞)) * ENNReal.ofReal δ := by
  apply le_trans _ (scale.law_clear_closed_gap_window_le s u i hit clear center δ)
  exact measure_mono fun _ h => ⟨h.1, h.2.le⟩

end Multiscale
end ImbrieModel
