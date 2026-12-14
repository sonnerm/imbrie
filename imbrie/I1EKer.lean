import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# I1EKer: the Fourier kernel of `f_δ` and the two scalar estimates behind (S3)

Round of 2026-12-07, worker B2 (stage B2-1). Source at the tip: `imbrie/i1_bounds.md` (IB) §1
l.62–67 (the constants of the cut-off: `c_m := ∫|u|^m|k(u)|du` for the Fourier density `k` of
`F(x) = χ(x)/x`, `k_m := ‖(χ^{(m)})^∧‖_{L¹}`), §2.2 (2.1) l.245–249 (`f_δ(x) = δ^{−1}∫k(u)e^{iux/δ}du`),
§2.4 the proof of (S3), items (b) and (c), l.387–396. LEAN-abs: a kernel `k : ℝ → ℂ`; no matrix.

**The kernel** (`Kern`): `k` measurable, with a continuous `k'` that is the derivative of `k` at every
`u ≠ 0`, and finite moments `∫|u|^j|k|`, `∫|u|^j|k'|` for `j ≤ 3`. `Kern.c j = ∫|u|^j|k(u)|du` is IB's
`c_j`; `Kern.kd j = ∫|u|^j|k'(u)|du` is IB's `k_j` for `j ≥ 1`: with IB's convention
`F(x) = ∫k(u)e^{iux}du`, integration by parts across the jump of `k` at `0` gives
`χ(x) = xF(x) = const + i∫k'(u)e^{iux}du`, so `χ^{(j)}` has the density `(iu)^{j−1}(−uk'(u))` and
`‖(χ^{(j)})^∧‖_{L¹} = ∫|u|^j|k'(u)|du` (see `imbrie/I1E_log.md` §1; not a Lean theorem: the abstract
kernel is not tied to a cut-off here). The actual kernel `PZ.kχ` (`PZFourier.lean`) is of this
form: it jumps at `0` (by `−i`), and off `0` its derivative is `iψ`, `ψ` a Schwartz function
(`PZ.ψ`); this is why `k` is required to be differentiable only off `0`.

* `integral_scale`, `integrable_scale`: `∫|v|^j g(δv)dv = δ^{−(j+1)}∫|u|^j g(u)du`;
  `Kern.integral_k`: `∫|v|^j|k(δv)|dv = δ^{−(j+1)}c_j` (the factor `δ^{−(m+1)}` of (S2)).
* `Kern.norm_sub_le_integral`: `‖k(bv) − k(av)‖ ≤ ∫_a^b|v||k'(sv)|ds` (`v ≠ 0`, `0 < a ≤ b`).
* **`Kern.integral_norm_sub_le`**, `integral_norm_sub_le'` (item (c) of the proof of (S3), the
  derivative in the window `δ`, "on the function side"): for `0 < a ≤ b`,
  `∫|v|^j‖k(bv) − k(av)‖dv ≤ (b − a)a^{−(j+2)}k_{j+1}` (Tonelli; the jump of `k` at `0` is a null
  set). In the operator formula this is the term `k_{m+1}δ^{−(m+2)}|∂δ|` of IB l.391–394.
-/

set_option autoImplicit false

noncomputable section

namespace I1EKer

open MeasureTheory Filter Set

/-- A Fourier kernel with a derivative off `0` and moments up to order `3`. -/
structure Kern where
  k : ℝ → ℂ
  k' : ℝ → ℂ
  meas : Measurable k
  cont' : Continuous k'
  hd : ∀ u : ℝ, u ≠ 0 → HasDerivAt k (k' u) u
  mom : ∀ j : ℕ, j ≤ 3 → Integrable (fun u : ℝ => |u| ^ j * ‖k u‖)
  mom' : ∀ j : ℕ, j ≤ 3 → Integrable (fun u : ℝ => |u| ^ j * ‖k' u‖)

namespace Kern

variable (K : Kern)

/-- `c_j = ∫|u|^j|k(u)|du` (IB l.65). -/
def c (j : ℕ) : ℝ := ∫ u, |u| ^ j * ‖K.k u‖

/-- `k_j = ∫|u|^j|k'(u)|du` (IB's `‖(χ^{(j)})^∧‖_{L¹}`, l.66; module docstring). -/
def kd (j : ℕ) : ℝ := ∫ u, |u| ^ j * ‖K.k' u‖

theorem c_nonneg (j : ℕ) : 0 ≤ K.c j := integral_nonneg fun u => by positivity

theorem kd_nonneg (j : ℕ) : 0 ≤ K.kd j := integral_nonneg fun u => by positivity

end Kern

/-- Scaling of a moment: `∫|v|^j g(δv)dv = δ^{−(j+1)}∫|u|^j g(u)du`. -/
theorem integral_scale (g : ℝ → ℝ) (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ v, |v| ^ j * g (δ * v) = (δ ^ (j + 1))⁻¹ * ∫ u, |u| ^ j * g u := by
  have h1 : ∀ v : ℝ, |v| ^ j * g (δ * v) = (δ ^ j)⁻¹ * (|δ * v| ^ j * g (δ * v)) := by
    intro v
    rw [abs_mul, abs_of_pos hδ, mul_pow]
    field_simp
  simp_rw [h1]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun u => |u| ^ j * g u) δ,
    abs_of_pos (inv_pos.2 hδ), smul_eq_mul, pow_succ]
  field_simp

theorem integrable_scale {g : ℝ → ℝ} {j : ℕ} (hg : Integrable (fun u => |u| ^ j * g u)) {δ : ℝ}
    (hδ : 0 < δ) : Integrable (fun v => |v| ^ j * g (δ * v)) := by
  have h1 : (fun v : ℝ => |v| ^ j * g (δ * v)) =
      fun v => (δ ^ j)⁻¹ * ((fun u => |u| ^ j * g u) (δ * v)) := by
    funext v
    simp only
    rw [abs_mul, abs_of_pos hδ, mul_pow]
    field_simp
  rw [h1]
  exact (hg.comp_mul_left' hδ.ne').const_mul _

namespace Kern

variable (K : Kern)

theorem integrable_k (j : ℕ) (hj : j ≤ 3) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun v : ℝ => |v| ^ j * ‖K.k (δ * v)‖) :=
  integrable_scale (g := fun u => ‖K.k u‖) (K.mom j hj) hδ

theorem integral_k (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ v : ℝ, |v| ^ j * ‖K.k (δ * v)‖ = (δ ^ (j + 1))⁻¹ * K.c j :=
  integral_scale (fun u => ‖K.k u‖) j hδ

theorem integrable_k' (j : ℕ) (hj : j ≤ 3) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun v : ℝ => |v| ^ j * ‖K.k' (δ * v)‖) :=
  integrable_scale (g := fun u => ‖K.k' u‖) (K.mom' j hj) hδ

theorem integral_k' (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ v : ℝ, |v| ^ j * ‖K.k' (δ * v)‖ = (δ ^ (j + 1))⁻¹ * K.kd j :=
  integral_scale (fun u => ‖K.k' u‖) j hδ

/-- For `v ≠ 0` and `0 < a ≤ b`: `‖k(bv) − k(av)‖ ≤ ∫_a^b |v| ‖k'(sv)‖ ds`. -/
theorem norm_sub_le_integral {v : ℝ} (hv : v ≠ 0) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖K.k (b * v) - K.k (a * v)‖ ≤ ∫ s in a..b, |v| * ‖K.k' (s * v)‖ := by
  have hd : ∀ s ∈ uIcc a b, HasDerivAt (fun s => K.k (s * v)) (v • K.k' (s * v)) s := by
    intro s hs
    have hs0 : 0 < s := by
      rw [uIcc_of_le hab] at hs
      exact ha.trans_le hs.1
    have h1 := K.hd (s * v) (mul_ne_zero hs0.ne' hv)
    have h2 : HasDerivAt (fun s : ℝ => s * v) v s := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id s).mul_const v
    exact h1.scomp s h2
  have hcont : Continuous fun s : ℝ => v • K.k' (s * v) :=
    (K.cont'.comp (continuous_id.mul continuous_const)).const_smul v
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable a b)]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans (le_of_eq ?_)
  congr 1
  ext s
  rw [norm_smul, Real.norm_eq_abs]

/-- **The finite difference in the scale, (c) of the proof of (S3).** For `0 < a ≤ b`:
`∫ |v|^j ‖k(bv) − k(av)‖ dv ≤ (b − a) a^{−(j+2)} k_{j+1}`. -/
theorem integral_norm_sub_le (j : ℕ) (hj : j ≤ 2) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ v, |v| ^ j * ‖K.k (b * v) - K.k (a * v)‖ ≤ (b - a) * ((a ^ (j + 2))⁻¹ * K.kd (j + 1)) := by
  set F : ℝ → ℝ → ℝ := fun v s => |v| ^ (j + 1) * ‖K.k' (s * v)‖ with hF
  have hFc : Continuous (Function.uncurry F) :=
    ((continuous_abs.comp continuous_fst).pow (j + 1)).mul
      ((K.cont'.comp (continuous_snd.mul continuous_fst)).norm)
  have hmeas : AEStronglyMeasurable (fun v : ℝ => |v| ^ j * ‖K.k (b * v) - K.k (a * v)‖) volume := by
    have h1 : Measurable fun v : ℝ => K.k (b * v) := K.meas.comp (measurable_const_mul b)
    have h2 : Measurable fun v : ℝ => K.k (a * v) := K.meas.comp (measurable_const_mul a)
    exact ((continuous_abs.pow j).measurable.mul (h1.sub h2).norm).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume] fun v : ℝ => |v| ^ j * ‖K.k (b * v) - K.k (a * v)‖ :=
    Eventually.of_forall fun v => by positivity
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
  have hkd := K.kd_nonneg (j + 1)
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  have hRHS : 0 ≤ (b - a) * ((a ^ (j + 2))⁻¹ * K.kd (j + 1)) := by positivity
  refine ENNReal.toReal_le_of_le_ofReal hRHS ?_
  have hpt : ∀ᵐ v ∂(volume : Measure ℝ),
      ENNReal.ofReal (|v| ^ j * ‖K.k (b * v) - K.k (a * v)‖) ≤
        ∫⁻ s in Ioc a b, ENNReal.ofReal (F v s) := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with v hv
    have h1 := K.norm_sub_le_integral hv ha hab
    have hint : IntegrableOn (fun s => F v s) (Ioc a b) :=
      (hFc.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun s => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |v| ^ j * ‖K.k (b * v) - K.k (a * v)‖ ≤ |v| ^ j * ∫ s in a..b, |v| * ‖K.k' (s * v)‖ :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ∫ s in a..b, F v s := by
          rw [← intervalIntegral.integral_const_mul]
          congr 1
          ext s
          simp only [hF]
          ring
      _ = ∫ s in Ioc a b, F v s := intervalIntegral.integral_of_le hab
  calc ∫⁻ v, ENNReal.ofReal (|v| ^ j * ‖K.k (b * v) - K.k (a * v)‖)
      ≤ ∫⁻ v, ∫⁻ s in Ioc a b, ENNReal.ofReal (F v s) := lintegral_mono_ae hpt
    _ = ∫⁻ s in Ioc a b, ∫⁻ v, ENNReal.ofReal (F v s) :=
        lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp hFc.measurable).aemeasurable
    _ = ∫⁻ s in Ioc a b, ENNReal.ofReal ((s ^ (j + 1 + 1))⁻¹ * K.kd (j + 1)) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        have hs0 : 0 < s := ha.trans hs.1
        rw [← ofReal_integral_eq_lintegral_ofReal (K.integrable_k' (j + 1) (by omega) hs0)
          (Eventually.of_forall fun v => by positivity), K.integral_k' (j + 1) hs0]
    _ ≤ ∫⁻ s in Ioc a b, ENNReal.ofReal ((a ^ (j + 2))⁻¹ * K.kd (j + 1)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs => ENNReal.ofReal_le_ofReal ?_
        refine mul_le_mul_of_nonneg_right ?_ hkd
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le hs.1.le _)
    _ = ENNReal.ofReal ((a ^ (j + 2))⁻¹ * K.kd (j + 1)) * ENNReal.ofReal (b - a) := by
        rw [setLIntegral_const, Real.volume_Ioc]
    _ = ENNReal.ofReal ((b - a) * ((a ^ (j + 2))⁻¹ * K.kd (j + 1))) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- The same in either order: `∫ |v|^j ‖k(bv) − k(av)‖ ≤ |b − a| min(a,b)^{−(j+2)} k_{j+1}`. -/
theorem integral_norm_sub_le' (j : ℕ) (hj : j ≤ 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ v, |v| ^ j * ‖K.k (b * v) - K.k (a * v)‖ ≤
      |b - a| * ((min a b ^ (j + 2))⁻¹ * K.kd (j + 1)) := by
  rcases le_total a b with hab | hab
  · rw [abs_of_nonneg (sub_nonneg.2 hab), min_eq_left hab]
    exact K.integral_norm_sub_le j hj ha hab
  · rw [abs_of_nonpos (sub_nonpos.2 hab), min_eq_right hab, neg_sub]
    have h := K.integral_norm_sub_le j hj hb hab
    have he : (fun v : ℝ => |v| ^ j * ‖K.k (b * v) - K.k (a * v)‖) =
        fun v => |v| ^ j * ‖K.k (a * v) - K.k (b * v)‖ := by
      funext v
      rw [norm_sub_rev]
    rw [he]
    exact h

end Kern

end I1EKer
