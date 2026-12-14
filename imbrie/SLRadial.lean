import imbrie.SLPolar
import imbrie.BareRank

/-! # The radial pivot: per-box price of one scalar test (Type I)

Coordinates `κ` of a box, a block `S ⊆ κ` that is dilated, the rest are spectators. A scalar
`F` and a set `D` (the domain of a formal history) such that `F` *expands along the dilation
of `S` on pairs of points of `D`*:

  `x ∈ D`, `u > 0`, `dil S u x ∈ D`, `k ∈ S`  ⟹  `s |u - 1| |x k| ≤ |F (dil S u x) - F x|`.

Then for independent coordinates with densities at most `ρ₀` on `[-1,1]`,

  `law (D ∩ {|F - c| ≤ t}) ≤ |S| (2ρ₀)^|κ| · 2t/s`.

Nothing is assumed about the shape of `D` (it need not be a cone or dilation stable, and its
ray sections need not be intervals), and `F` need not be differentiable. `expands_of_split`
derives the expansion from: `F = Λ + G` on `D`, `Λ` exactly homogeneous of degree one on `D`,
`|Λ| ≥ g · (sup norm on S)` on `D`, and `G` with radial increments at most `η₀ g`.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace ImbrieModel.SLRadial
open SLPolar

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Radial expansion of `F` on pairs of points of `D`, at rate `s` per unit of the sup norm
of the dilated block. -/
def Expands (S : Finset κ) (D : Set (κ → ℝ)) (F : (κ → ℝ) → ℝ) (s : ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → ∀ k ∈ S,
    s * |u - 1| * |x k| ≤ |F (dil S u x) - F x|

omit [Fintype κ] in
theorem dil_dil (S : Finset κ) (u v : ℝ) (y : κ → ℝ) : dil S u (dil S v y) = dil S (u * v) y := by
  funext k
  by_cases h : k ∈ S <;> simp [dil, h, mul_assoc]

omit [Fintype κ] in
/-- A radial slice of the window has length at most `2t/s`. -/
theorem slice_le (S : Finset κ) (D : Set (κ → ℝ)) (F : (κ → ℝ) → ℝ) {s t : ℝ} (c : ℝ)
    (hs : 0 < s) (exp : Expands S D F s) (y : κ → ℝ) (unit : UnitOn S y) :
    volume {u : ℝ | u ∈ Ioc (0:ℝ) 1 ∧ dil S u y ∈ {x | x ∈ D ∧ |F x - c| ≤ t}} ≤
      ENNReal.ofReal (2 * t / s) := by
  refine (Real.volume_le_diam _).trans (Metric.ediam_le fun u hu u' hu' => ?_)
  obtain ⟨k, hk, one⟩ := unit.2
  have pos : 0 < u := hu.1.1
  have same : dil S (u' / u) (dil S u y) = dil S u' y := by
    rw [dil_dil, div_mul_cancel₀ _ pos.ne']
  have step := exp _ hu.2.1 (u' / u) (div_pos hu'.1.1 pos) (same ▸ hu'.2.1) k hk
  rw [same] at step
  have size : |dil S u y k| = u := by
    simp [dil, hk, abs_mul, one, abs_of_pos pos]
  have ratio : |u' / u - 1| * u = |u' - u| := by
    rw [← abs_of_pos pos, ← abs_mul, abs_of_pos pos]
    congr 1
    field_simp
  have near : |F (dil S u' y) - F (dil S u y)| ≤ 2 * t := by
    have a := abs_le.mp hu.2.2
    have b := abs_le.mp hu'.2.2
    exact abs_le.mpr ⟨by linarith [a.1, a.2, b.1, b.2], by linarith [a.1, a.2, b.1, b.2]⟩
  rw [size, mul_assoc, ratio] at step
  rw [edist_dist, Real.dist_eq, abs_sub_comm]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ hs]
  linarith

/-- **Lebesgue form of the radial pivot.** -/
theorem volume_window_le (S : Finset κ) (hS : S.Nonempty) (D : Set (κ → ℝ))
    (F : (κ → ℝ) → ℝ) {s t : ℝ} (c : ℝ) (hs : 0 < s) (exp : Expands S D F s)
    (meas : MeasurableSet {x | x ∈ D ∧ |F x - c| ≤ t}) :
    volume ({x | x ∈ D ∧ |F x - c| ≤ t} ∩ univ.pi fun _ : κ => Icc (-1:ℝ) 1) ≤
      S.card * 2 ^ Fintype.card κ * ENNReal.ofReal (2 * t / s) :=
  volume_le_of_radial_slices S hS meas _ fun y unit _ => slice_le S D F c hs exp y unit

theorem pi_unif_eq (κ : Type*) [Fintype κ] :
    Measure.pi (fun _ : κ => WeakLink.unif) =
      ((2:ℝ≥0∞)⁻¹) ^ Fintype.card κ •
        (volume : Measure (κ → ℝ)).restrict (univ.pi fun _ => Icc (-1:ℝ) 1) := by
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hs),
    ← Set.pi_inter_distrib, volume_pi_pi]
  simp only [WeakLink.unif, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hs _), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

omit [DecidableEq κ] in
/-- Independent coordinates with densities at most `ρ₀` on `[-1,1]` are dominated by `ρ₀^|κ|`
times Lebesgue measure on the cube. -/
theorem marginals_le_volume (P : DisorderLaw) (coord : κ → ℤ × Fin 3) (E : Set (κ → ℝ)) :
    Measure.pi (fun i => P.marginal (coord i)) E ≤
      (P.densityBound : ℝ≥0∞) ^ Fintype.card κ *
        volume (E ∩ univ.pi fun _ : κ => Icc (-1:ℝ) 1) := by
  have cmp := finite_marginals_le_uniform P coord E
  rw [Measure.smul_apply, smul_eq_mul, pi_unif_eq, Measure.smul_apply, smul_eq_mul] at cmp
  refine cmp.trans ?_
  rw [← mul_assoc, ← mul_pow, mul_comm 2, mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  rw [Measure.restrict_apply' (MeasurableSet.univ_pi fun _ => measurableSet_Icc)]

/-- **Type I per-box price, radial pivot.** The law of `{x ∈ D, |F x - c| ≤ t}` is at most
`|S| (2ρ₀)^|κ| · 2t/s` when `F` expands radially at rate `s` on `D`. -/
theorem law_window_le (P : DisorderLaw) (coord : κ → ℤ × Fin 3) (S : Finset κ)
    (hS : S.Nonempty) (D : Set (κ → ℝ)) (F : (κ → ℝ) → ℝ) {s t : ℝ} (c : ℝ) (hs : 0 < s)
    (exp : Expands S D F s) (meas : MeasurableSet {x | x ∈ D ∧ |F x - c| ≤ t}) :
    Measure.pi (fun i => P.marginal (coord i)) {x | x ∈ D ∧ |F x - c| ≤ t} ≤
      S.card * (2 * (P.densityBound : ℝ≥0∞)) ^ Fintype.card κ * ENNReal.ofReal (2 * t / s) := by
  refine (marginals_le_volume P coord _).trans ?_
  refine (mul_le_mul_right (volume_window_le S hS D F c hs exp meas) _).trans_eq ?_
  rw [mul_pow]
  ring

omit [Fintype κ] in
/-- **Expansion from a homogeneous part and a slow remainder.** On `D`: `Λ` is exactly
homogeneous of degree one under dilation of `S`, `|Λ x| ≥ g |x k|` for `k ∈ S` (a gap
normalized by any radius that dominates the sup norm of `S`), and `F - Λ` changes by at
most `η₀ g |u - 1| N x`, where `N x` is any bound on the block (`|x k| ≤ N x` for `k ∈ S`),
for instance its Euclidean radius. -/
theorem expands_of_split (S : Finset κ) (D : Set (κ → ℝ)) (F Λ N : (κ → ℝ) → ℝ) {g η₀ : ℝ}
    (hom : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → Λ (dil S u x) = u * Λ x)
    (gap : ∀ x ∈ D, g * N x ≤ |Λ x|)
    (norm : ∀ x ∈ D, ∀ k ∈ S, |x k| ≤ N x) (hg : 0 ≤ g) (hη : η₀ ≤ 1)
    (rem : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      |(F (dil S u x) - Λ (dil S u x)) - (F x - Λ x)| ≤ η₀ * g * |u - 1| * N x) :
    Expands S D F ((1 - η₀) * g) := by
  intro x hx u hu hux k hk
  have main : |Λ (dil S u x) - Λ x| = |u - 1| * |Λ x| := by
    rw [hom x hx u hu hux, ← abs_mul]
    congr 1
    ring
  have r := rem x hx u hu hux
  have lower : |u - 1| * (g * N x) ≤ |Λ (dil S u x) - Λ x| := by
    rw [main]
    exact mul_le_mul_of_nonneg_left (gap x hx) (abs_nonneg _)
  have tri : |Λ (dil S u x) - Λ x| ≤ |F (dil S u x) - F x| +
      |(F (dil S u x) - Λ (dil S u x)) - (F x - Λ x)| := by
    have := abs_sub_abs_le_abs_sub (Λ (dil S u x) - Λ x) (F (dil S u x) - F x)
    have e' : Λ (dil S u x) - Λ x - (F (dil S u x) - F x) =
        -((F (dil S u x) - Λ (dil S u x)) - (F x - Λ x)) := by ring
    rw [e', abs_neg] at this
    linarith
  have size : (1 - η₀) * g * |u - 1| * |x k| ≤ (1 - η₀) * g * |u - 1| * N x :=
    mul_le_mul_of_nonneg_left (norm x hx k hk)
      (mul_nonneg (mul_nonneg (by linarith) hg) (abs_nonneg _))
  have hring : (1 - η₀) * g * |u - 1| * N x =
      |u - 1| * (g * N x) - η₀ * g * |u - 1| * N x := by ring
  linarith

end ImbrieModel.SLRadial
