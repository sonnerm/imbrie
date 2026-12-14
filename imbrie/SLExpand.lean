import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Volume of a window under a map that expands in weighted sup norms

The analytic core shared by the Type I and Type II seed prices. A map `F` of `m` pivot
variables into `ℝ^m`, defined on an arbitrary set `A`, which satisfies an *incremental*
weighted row-dominance inequality on pairs of points of `A`, has

  `volume (A ∩ {x | ∀ v, |F x v - c v| ≤ r v}) ≤ ∏ v, 2 r v / ((1 - η) g v)`.

No differentiability, no Jacobian, no change of variables and no structure of `A` (convexity,
product of intervals, measurability) is used: the inverse of `F` on its image is Lipschitz
between weighted sup norms, and Lebesgue measure on `ι → ℝ` is Hausdorff measure for the sup
metric. Passing to a subfamily of rows with the other pivots frozen is the same hypothesis
with fewer variables.
-/

noncomputable section
open MeasureTheory Set

namespace ImbrieModel.SLExpand

variable {ι : Type*} [Fintype ι]

/-- A map that does not decrease sup distances on `B` does not decrease volume. -/
theorem volume_le_of_sup_expanding (B : Set (ι → ℝ)) (Φ : (ι → ℝ) → ι → ℝ)
    (exp : ∀ y ∈ B, ∀ y' ∈ B, dist y y' ≤ dist (Φ y) (Φ y')) : volume B ≤ volume (Φ '' B) := by
  have inj : InjOn Φ B := fun y hy y' hy' h => by
    have := exp y hy y' hy'
    rw [h, dist_self] at this
    exact dist_le_zero.mp this
  let ψ := Function.invFunOn Φ B
  have left : ∀ y ∈ B, ψ (Φ y) = y := fun y hy => inj.leftInvOn_invFunOn hy
  have lip : LipschitzOnWith 1 ψ (Φ '' B) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
    rw [left y hy, left y' hy', NNReal.coe_one, one_mul]
    exact exp y hy y' hy'
  have img : ψ '' (Φ '' B) = B := by
    ext y
    constructor
    · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
      rwa [left y' hy']
    · intro hy
      exact ⟨Φ y, ⟨y, hy, rfl⟩, left y hy⟩
  have h := lip.hausdorffMeasure_image_le (d := Fintype.card ι) (Nat.cast_nonneg _)
  rw [img, hausdorffMeasure_pi_real] at h
  simpa using h

/-- **Window volume for an expanding map.** Domain scales `a`, range scales `b`: if for every
pair of points of `A` and every coordinate `k` some row `v` has
`|x' k - x k| / a k ≤ |F x' v - F x v| / b v`, then the part of `A` mapped into a box with
half-sides `r` has volume at most `∏ 2 r v a v / b v`. -/
theorem volume_le_of_expanding (A : Set (ι → ℝ)) (F : (ι → ℝ) → ι → ℝ) (a b : ι → ℝ)
    (ha : ∀ k, 0 < a k) (hb : ∀ v, 0 < b v)
    (exp : ∀ x ∈ A, ∀ x' ∈ A, ∀ k, ∃ v, |x' k - x k| / a k ≤ |F x' v - F x v| / b v)
    (c r : ι → ℝ) :
    volume (A ∩ {x | ∀ v, |F x v - c v| ≤ r v}) ≤ ∏ v, ENNReal.ofReal (2 * r v * a v / b v) := by
  classical
  let s : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := Matrix.toLin' (Matrix.diagonal a)
  have s_apply (y : ι → ℝ) (k : ι) : s y k = a k * y k := by
    simp [s, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  set A' := A ∩ {x | ∀ v, |F x v - c v| ≤ r v} with hA'
  let B : Set (ι → ℝ) := s ⁻¹' A'
  have image : s '' B = A' := by
    apply image_preimage_eq
    intro x
    refine ⟨fun k => x k / a k, funext fun k => ?_⟩
    rw [s_apply]
    field_simp [(ha k).ne']
  have det : LinearMap.det s = ∏ k, a k := by
    simp [s, LinearMap.det_toLin', Matrix.det_diagonal]
  have pos : 0 ≤ ∏ k, a k := Finset.prod_nonneg fun k _ => (ha k).le
  let Φ (y : ι → ℝ) (v : ι) : ℝ := F (s y) v / b v
  have expand : ∀ y ∈ B, ∀ y' ∈ B, dist y y' ≤ dist (Φ y) (Φ y') := by
    intro y hy y' hy'
    refine (dist_pi_le_iff dist_nonneg).mpr fun k => ?_
    obtain ⟨v, hv⟩ := exp (s y') hy'.1 (s y) hy.1 k
    have left : |s y k - s y' k| / a k = dist (y k) (y' k) := by
      rw [s_apply, s_apply, ← mul_sub, abs_mul, abs_of_pos (ha k), Real.dist_eq]
      field_simp [(ha k).ne']
    have right : |F (s y) v - F (s y') v| / b v = dist (Φ y v) (Φ y' v) := by
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (hb v)]
    rw [left, right] at hv
    exact hv.trans (dist_le_pi_dist (Φ y) (Φ y') v)
  have window : Φ '' B ⊆ univ.pi fun v => Icc ((c v - r v) / b v) ((c v + r v) / b v) := by
    rintro _ ⟨y, hy, rfl⟩ v _
    have h := abs_le.mp (hy.2 v)
    constructor
    · exact div_le_div_of_nonneg_right (by linarith [h.1]) (hb v).le
    · exact div_le_div_of_nonneg_right (by linarith [h.2]) (hb v).le
  calc volume A' = ENNReal.ofReal |LinearMap.det s| * volume B := by
        rw [← image, Measure.addHaar_image_linearMap]
    _ ≤ ENNReal.ofReal (∏ k, a k) * volume (Φ '' B) := by
        rw [det, abs_of_nonneg pos]
        exact mul_le_mul_right (volume_le_of_sup_expanding B Φ expand) _
    _ ≤ ENNReal.ofReal (∏ k, a k) *
          volume (univ.pi fun v => Icc ((c v - r v) / b v) ((c v + r v) / b v)) :=
        mul_le_mul_right (measure_mono window) _
    _ = ∏ v, ENNReal.ofReal (2 * r v * a v / b v) := by
        rw [volume_pi_pi, ENNReal.ofReal_prod_of_nonneg fun k _ => (ha k).le,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (ha v).le]
        congr 1
        field_simp [(hb v).ne']
        ring

/-- **Incremental weighted row dominance gives expansion.** Row `v` moves by at least
`g v` times the increment of its own pivot minus `α v k` times the increments of the others,
and `∑_{k ≠ v} α v k w k ≤ η g v w v` with `η < 1`. -/
theorem expanding_of_rows [DecidableEq ι] (A : Set (ι → ℝ)) (F : (ι → ℝ) → ι → ℝ) (g w : ι → ℝ)
    (α : ι → ι → ℝ) {η : ℝ} (hg : ∀ v, 0 < g v) (hw : ∀ v, 0 < w v) (hη : η < 1)
    (hα : ∀ v k, 0 ≤ α v k)
    (dom : ∀ v, ∑ k ∈ Finset.univ.erase v, α v k * w k ≤ η * (g v * w v))
    (rows : ∀ x ∈ A, ∀ x' ∈ A, ∀ v,
      g v * |x' v - x v| - ∑ k ∈ Finset.univ.erase v, α v k * |x' k - x k| ≤ |F x' v - F x v|) :
    ∀ x ∈ A, ∀ x' ∈ A, ∀ k, ∃ v,
      |x' k - x k| / w k ≤ |F x' v - F x v| / ((1 - η) * (g v * w v)) := by
  intro x hx x' hx' k
  let q (j : ι) : ℝ := |x' j - x j| / w j
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ q ⟨k, Finset.mem_univ k⟩
  refine ⟨v, (hv k (Finset.mem_univ k)).trans ?_⟩
  have m0 : 0 ≤ q v := div_nonneg (abs_nonneg _) (hw v).le
  have each (j : ι) : |x' j - x j| ≤ q v * w j := by
    have := hv j (Finset.mem_univ j)
    rwa [div_le_iff₀ (hw j)] at this
  have own : |x' v - x v| = q v * w v := by
    simp only [q]
    field_simp [(hw v).ne']
  have off : ∑ j ∈ Finset.univ.erase v, α v j * |x' j - x j| ≤ q v * (η * (g v * w v)) :=
    calc ∑ j ∈ Finset.univ.erase v, α v j * |x' j - x j|
        ≤ ∑ j ∈ Finset.univ.erase v, q v * (α v j * w j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc α v j * |x' j - x j| ≤ α v j * (q v * w j) :=
                mul_le_mul_of_nonneg_left (each j) (hα v j)
            _ = q v * (α v j * w j) := by ring
      _ = q v * ∑ j ∈ Finset.univ.erase v, α v j * w j := by rw [Finset.mul_sum]
      _ ≤ q v * (η * (g v * w v)) := mul_le_mul_of_nonneg_left (dom v) m0
  have row := rows x hx x' hx' v
  rw [own] at row
  have scale : 0 < (1 - η) * (g v * w v) := mul_pos (by linarith) (mul_pos (hg v) (hw v))
  rw [le_div_iff₀ scale]
  have hring : q v * ((1 - η) * (g v * w v)) = g v * (q v * w v) - q v * (η * (g v * w v)) := by
    ring
  linarith

/-- **Window volume under incremental weighted row dominance.** The weights do not enter the
bound. -/
theorem volume_le_of_rows [DecidableEq ι] (A : Set (ι → ℝ)) (F : (ι → ℝ) → ι → ℝ) (g w : ι → ℝ)
    (α : ι → ι → ℝ) {η : ℝ} (hg : ∀ v, 0 < g v) (hw : ∀ v, 0 < w v) (hη : η < 1)
    (hα : ∀ v k, 0 ≤ α v k)
    (dom : ∀ v, ∑ k ∈ Finset.univ.erase v, α v k * w k ≤ η * (g v * w v))
    (rows : ∀ x ∈ A, ∀ x' ∈ A, ∀ v,
      g v * |x' v - x v| - ∑ k ∈ Finset.univ.erase v, α v k * |x' k - x k| ≤ |F x' v - F x v|)
    (c r : ι → ℝ) :
    volume (A ∩ {x | ∀ v, |F x v - c v| ≤ r v}) ≤
      ∏ v, ENNReal.ofReal (2 * r v / ((1 - η) * g v)) := by
  have scale (v : ι) : 0 < (1 - η) * (g v * w v) :=
    mul_pos (by linarith) (mul_pos (hg v) (hw v))
  refine (volume_le_of_expanding A F w (fun v => (1 - η) * (g v * w v)) hw scale
    (expanding_of_rows A F g w α hg hw hη hα dom rows) c r).trans_eq ?_
  refine Finset.prod_congr rfl fun v _ => ?_
  congr 1
  have := (hw v).ne'
  have := (hg v).ne'
  have : (1 - η) ≠ 0 := by linarith
  field_simp

end ImbrieModel.SLExpand
