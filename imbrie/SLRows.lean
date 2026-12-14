import imbrie.SLExpand
import imbrie.SLRadial

/-! # Several rows with radial pivots in disjoint blocks (Type II rectangle)

Coordinates `κ`, blocks `b : κ → Option ι` (`none` = spectator), one row `F · v` per block
`v`, whose pivot is the dilation parameter of that block. An ordinary field pivot is a block
with one coordinate. `RowsExpand` is the incremental weighted row dominance along joint
dilations, on pairs of points of the domain `D`.

Proved here: every joint radial slice of the window has volume at most
`∏ 2 r v / ((1 - η) g v)` (`slice_le`). The passage from slices to the law needs the polar
decomposition of Lebesgue measure on the cube in all blocks at once. It is stated as the
proposition `MultiPolar` and is NOT proved here (for one block it is
`SLPolar.volume_le_of_radial_slices`). `law_rows_le` is the rectangle bound conditional on
`MultiPolar`.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace ImbrieModel.SLRows

variable {κ ι : Type*}

/-- Dilate block `v` by `u v`; coordinates with `b k = none` are spectators. -/
def dilB (b : κ → Option ι) (u : ι → ℝ) (y : κ → ℝ) : κ → ℝ :=
  fun k => match b k with
    | some v => u v * y k
    | none => y k

/-- `N` is the sup norm of `x` on block `v`. -/
def IsNorm (b : κ → Option ι) (x : κ → ℝ) (v : ι) (N : ℝ) : Prop :=
  (∀ k, b k = some v → |x k| ≤ N) ∧ ∃ k, b k = some v ∧ |x k| = N

/-- Every block of `y` has sup norm one. -/
def UnitOnB (b : κ → Option ι) (y : κ → ℝ) : Prop := ∀ v, IsNorm b y v 1

/-- Incremental weighted row dominance along joint dilations, on pairs of points of `D`. -/
def RowsExpand [Fintype ι] [DecidableEq ι] (b : κ → Option ι) (D : Set (κ → ℝ))
    (F : (κ → ℝ) → ι → ℝ) (g : ι → ℝ) (α : ι → ι → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ι → ℝ, (∀ v, 0 < u v) → dilB b u x ∈ D →
    ∀ N : ι → ℝ, (∀ v, IsNorm b x v (N v)) → ∀ v,
      g v * (|u v - 1| * N v) - ∑ k ∈ Finset.univ.erase v, α v k * (|u k - 1| * N k) ≤
        |F (dilB b u x) v - F x v|

theorem dilB_dilB (b : κ → Option ι) (u u' : ι → ℝ) (y : κ → ℝ) :
    dilB b u' (dilB b u y) = dilB b (fun v => u' v * u v) y := by
  funext k
  unfold dilB
  cases b k <;> simp [mul_assoc]

theorem isNorm_dilB (b : κ → Option ι) {y : κ → ℝ} (unit : UnitOnB b y) (u : ι → ℝ)
    (pos : ∀ v, 0 < u v) (v : ι) : IsNorm b (dilB b u y) v (u v) := by
  obtain ⟨le, k, hk, one⟩ := unit v
  have val (j : κ) (hj : b j = some v) : |dilB b u y j| = u v * |y j| := by
    simp [dilB, hj, abs_mul, abs_of_pos (pos v)]
  refine ⟨fun j hj => ?_, k, hk, ?_⟩
  · rw [val j hj]
    simpa using mul_le_mul_of_nonneg_left (le j hj) (pos v).le
  · rw [val k hk, one, mul_one]

/-- **A joint radial slice of the window.** -/
theorem slice_le [Fintype ι] [DecidableEq ι] (b : κ → Option ι) (D : Set (κ → ℝ))
    (F : (κ → ℝ) → ι → ℝ) (g w : ι → ℝ) (α : ι → ι → ℝ) {η : ℝ} (hg : ∀ v, 0 < g v)
    (hw : ∀ v, 0 < w v) (hη : η < 1) (hα : ∀ v k, 0 ≤ α v k)
    (dom : ∀ v, ∑ k ∈ Finset.univ.erase v, α v k * w k ≤ η * (g v * w v))
    (rows : RowsExpand b D F g α) (c r : ι → ℝ) (y : κ → ℝ) (unit : UnitOnB b y) :
    volume {u : ι → ℝ | (∀ v, u v ∈ Ioc (0:ℝ) 1) ∧
        dilB b u y ∈ {x | x ∈ D ∧ ∀ v, |F x v - c v| ≤ r v}} ≤
      ∏ v, ENNReal.ofReal (2 * r v / ((1 - η) * g v)) := by
  let A : Set (ι → ℝ) := {u | (∀ v, 0 < u v) ∧ dilB b u y ∈ D}
  have sub : {u : ι → ℝ | (∀ v, u v ∈ Ioc (0:ℝ) 1) ∧
      dilB b u y ∈ {x | x ∈ D ∧ ∀ v, |F x v - c v| ≤ r v}} ⊆
      A ∩ {u | ∀ v, |F (dilB b u y) v - c v| ≤ r v} :=
    fun u hu => ⟨⟨fun v => (hu.1 v).1, hu.2.1⟩, hu.2.2⟩
  refine (measure_mono sub).trans
    (SLExpand.volume_le_of_rows A (fun u => F (dilB b u y)) g w α hg hw hη hα dom ?_ c r)
  intro u hu u' hu' v
  have same : dilB b (fun j => u' j / u j) (dilB b u y) = dilB b u' y := by
    rw [dilB_dilB]
    congr 1
    funext j
    exact div_mul_cancel₀ _ (hu.1 j).ne'
  have step := rows _ hu.2 (fun j => u' j / u j) (fun j => div_pos (hu'.1 j) (hu.1 j))
    (same ▸ hu'.2) u (isNorm_dilB b unit u hu.1) v
  rw [same] at step
  have ratio (j : ι) : |u' j / u j - 1| * u j = |u' j - u j| := by
    rw [← abs_of_pos (hu.1 j), ← abs_mul, abs_of_pos (hu.1 j)]
    congr 1
    have := (hu.1 j).ne'
    field_simp
  simp only [ratio] at step
  exact step

/-- **Polar decomposition in several blocks (stated, not proved here).** If every joint
radial slice of a measurable set `E` through a point with all block norms one has volume at
most `W`, then `E ∩ cube` has volume at most `∏ (block sizes) · 2^|κ| · W`. For one block
this is `SLPolar.volume_le_of_radial_slices`. -/
def MultiPolar (κ ι : Type*) [Fintype κ] [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (b : κ → Option ι), (∀ v, ∃ k, b k = some v) → ∀ E : Set (κ → ℝ), MeasurableSet E →
    ∀ W : ℝ≥0∞,
      (∀ y : κ → ℝ, UnitOnB b y → (∀ k, |y k| ≤ 1) →
        volume {u : ι → ℝ | (∀ v, u v ∈ Ioc (0:ℝ) 1) ∧ dilB b u y ∈ E} ≤ W) →
      volume (E ∩ univ.pi fun _ : κ => Icc (-1:ℝ) 1) ≤
        (∏ v : ι, ((Finset.univ.filter fun k => b k = some v).card : ℝ≥0∞)) *
          2 ^ Fintype.card κ * W

/-- **Rectangle bound for one group of rows with radial pivots, conditional on
`MultiPolar`.** -/
theorem law_rows_le [Fintype κ] [Fintype ι] [DecidableEq ι] (polar : MultiPolar κ ι)
    (P : DisorderLaw) (coord : κ → ℤ × Fin 3) (b : κ → Option ι)
    (nonempty : ∀ v, ∃ k, b k = some v) (D : Set (κ → ℝ))
    (F : (κ → ℝ) → ι → ℝ) (g w : ι → ℝ) (α : ι → ι → ℝ) {η : ℝ} (hg : ∀ v, 0 < g v)
    (hw : ∀ v, 0 < w v) (hη : η < 1) (hα : ∀ v k, 0 ≤ α v k)
    (dom : ∀ v, ∑ k ∈ Finset.univ.erase v, α v k * w k ≤ η * (g v * w v))
    (rows : RowsExpand b D F g α) (c r : ι → ℝ)
    (meas : MeasurableSet {x | x ∈ D ∧ ∀ v, |F x v - c v| ≤ r v}) :
    Measure.pi (fun i => P.marginal (coord i)) {x | x ∈ D ∧ ∀ v, |F x v - c v| ≤ r v} ≤
      (∏ v : ι, ((Finset.univ.filter fun k => b k = some v).card : ℝ≥0∞)) *
        (2 * (P.densityBound : ℝ≥0∞)) ^ Fintype.card κ *
          ∏ v, ENNReal.ofReal (2 * r v / ((1 - η) * g v)) := by
  refine (SLRadial.marginals_le_volume P coord _).trans ?_
  refine (mul_le_mul_right (polar b nonempty _ meas _ fun y unit _ =>
    slice_le b D F g w α hg hw hη hα dom rows c r y unit) _).trans_eq ?_
  rw [mul_pow]
  ring

end ImbrieModel.SLRows
