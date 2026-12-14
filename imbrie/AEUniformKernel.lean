import imbrie.AEKernel
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
open MBL Filter Set
open scoped Classical Topology
namespace ImbrieModel.AE.Kernel
open RecordStage Birth.Stage

set_option backward.isDefEq.respectTransparency false in
theorem unit_smooth (χ : Cutoff) : ContDiff ℝ (⊤ : ℕ∞) (χ.fδ 1) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x = 0
  · subst x
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1)] with y hy
    have h := χ.zero y (abs_le.mpr ⟨hy.1.le,hy.2.le⟩)
    simp [Cutoff.fδ,h]
  · change ContDiffAt ℝ _ (fun y => χ.χ (y/1)/y) x
    simp only [div_one]
    exact χ.smooth.contDiffAt.div (g := fun t : ℝ => t) contDiffAt_id h

theorem unit_constants (χ : Cutoff) : ∃ B : ℝ, 1 ≤ B ∧ ∀ x,
    |deriv (χ.fδ 1) x| ≤ B ∧ |deriv (deriv (χ.fδ 1)) x| ≤ B := by
  let f := χ.fδ 1
  have hs : ContDiff ℝ (⊤ : ℕ∞) f := unit_smooth χ
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hs).2
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp h1).2
  let b := fun t => max |deriv f t| |deriv (deriv f) t|
  have hbc : Continuous b := h1.continuous.abs.max h2.continuous.abs
  obtain ⟨m,hm,hmx⟩ := isCompact_Icc.exists_isMaxOn (f := b)
    (nonempty_Icc.mpr (by norm_num : (-2:ℝ) ≤ 2)) hbc.continuousOn
  refine ⟨max 2 (b m), (by linarith [le_max_left (2:ℝ) (b m)]), fun x => ?_⟩
  by_cases hx : |x| ≤ 2
  · have hxm := (hmx (abs_le.mp hx)).trans (le_max_right 2 (b m))
    exact ⟨(le_max_left ..).trans hxm,(le_max_right ..).trans hxm⟩
  · have hx2 : 2 < |x| := lt_of_not_ge hx
    have hn : x ≠ 0 := by rintro rfl; norm_num at hx2
    have hg : f =ᶠ[𝓝 x] (fun t : ℝ => t⁻¹) := by
      filter_upwards [continuous_abs.continuousAt.eventually (Ioi_mem_nhds hx2)] with t ht
      simp [f,Cutoff.fδ,χ.one _ ht.le,one_div]
    have hi : |x⁻¹| ≤ 1 := by
      rw [abs_inv,inv_le_one₀ (abs_pos.mpr hn)]
      linarith
    have d1 : deriv f x = -(x⁻¹)^2 := by rw [hg.deriv_eq,deriv_inv,inv_pow]
    have d2 : deriv (deriv f) x = 2*(x⁻¹)^3 := by
      rw [hg.deriv.deriv_eq,deriv_inv']
      have he := ((((hasDerivAt_id x).pow 2).inv (pow_ne_zero 2 hn)).neg).deriv
      dsimp only [id_eq] at he
      change deriv (-(id ^ 2)⁻¹ : ℝ → ℝ) x = _
      rw [he]
      simp only [Pi.pow_apply,id_eq]
      field_simp
      ring
    rw [d1,d2,abs_neg,abs_pow,abs_mul,abs_pow]
    have hs2 : |x⁻¹|^2 ≤ 1 := pow_le_one₀ (abs_nonneg (x⁻¹)) hi
    have hs3 : |x⁻¹|^3 ≤ 1 := pow_le_one₀ (abs_nonneg (x⁻¹)) hi
    rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact ⟨hs2.trans ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)),
      (show 2*|x⁻¹|^3 ≤ 2 by linarith).trans (le_max_left _ _)⟩

theorem scaled (χ : Cutoff) {δ : ℝ} (hd : 0 < δ) :
    χ.fδ δ = fun x => δ⁻¹ * χ.fδ 1 (δ⁻¹*x) := by
  funext x
  simp only [Cutoff.fδ,div_eq_mul_inv,mul_inv_rev,inv_inv]
  rw [mul_comm δ⁻¹ x]
  field_simp

/-- One constant of the fixed cutoff works for every positive shell radius,
including repeated energy nodes. It is independent of volume and sample. -/
theorem uniform (χ : Cutoff) : ∃ B : ℝ, 1 ≤ B ∧ ∀ δ : ℝ, 0 < δ →
    (∀ x y, |first (χ.fδ δ) x y| ≤ B*(δ⁻¹)^2) ∧
    (∀ x y z, |second (χ.fδ δ) x y z| ≤ B*(δ⁻¹)^3) := by
  obtain ⟨B,hB,bounds⟩ := unit_constants χ
  refine ⟨B,hB,fun δ hd => ?_⟩
  let f := χ.fδ 1
  let c := δ⁻¹
  have hs : ContDiff ℝ (⊤ : ℕ∞) f := unit_smooth χ
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hs).2
  have di (x : ℝ) : HasDerivAt (χ.fδ δ) (c^2 * deriv f (c*x)) x := by
    rw [scaled χ hd]
    convert (((hs.differentiable (by simp) _).hasDerivAt.comp x
      ((hasDerivAt_id x).const_mul c)).const_mul c) using 1 <;> dsimp [c]
    ring
  have d1 : deriv (χ.fδ δ) = fun x => c^2 * deriv f (c*x) := funext fun x => (di x).deriv
  have ddi (x : ℝ) : HasDerivAt (deriv (χ.fδ δ)) (c^3 * deriv (deriv f) (c*x)) x := by
    rw [d1]
    convert (((h1.differentiable (by simp) _).hasDerivAt.comp x
      ((hasDerivAt_id x).const_mul c)).const_mul (c^2)) using 1 <;> dsimp
    ring
  have d := fun x => (di x).differentiableAt
  have dd := fun x => (ddi x).differentiableAt
  have hcp : 0 ≤ c := inv_nonneg.mpr hd.le
  constructor
  · apply first_bound _ d (Differentiable.continuous dd)
    intro x
    rw [(di x).deriv,abs_mul,abs_of_nonneg (pow_nonneg hcp _),mul_comm B]
    exact mul_le_mul_of_nonneg_left (bounds _).1 (pow_nonneg hcp _)
  · apply second_bound _ d (Differentiable.continuous dd) dd (mul_nonneg (by linarith) (pow_nonneg hcp _))
    intro x
    rw [(ddi x).deriv,abs_mul,abs_of_nonneg (pow_nonneg hcp _),mul_comm B]
    exact mul_le_mul_of_nonneg_left (bounds _).2 (pow_nonneg hcp _)

end ImbrieModel.AE.Kernel

