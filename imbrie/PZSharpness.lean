import imbrie.PZFourier

/-! # PZ · Universal `4 < Ksh χ` Lower Bound

For *every* smooth cutoff `χ : Cutoff`, `χ.fδ 1 1 = 0`, `deriv (χ.fδ 1) 1 = 0`, and
`χ.fδ 1 2 = 1 / 2`. Two applications of Lagrange's Mean Value Theorem produce `ξ ∈ (1, 2)` with
`deriv (χ.fδ 1) ξ = 1 / 2` and `η ∈ (1, 2)` with `1 / 2 < deriv (deriv (χ.fδ 1)) η`. Consequently
`1 / 2 < c2 χ` (`half_lt_c2`) and `4 < 8 * c2 χ ≤ Ksh χ` (`four_lt_Ksh`).
-/

noncomputable section

open MeasureTheory Complex
open scoped Classical Topology

namespace PZ

open ImbrieModel.Birth.Stage

/-! ## MVT lower bounds (`4 < Ksh χ`) -/

theorem fδ_one_eq_zero_of_abs_le (χ : Cutoff) {x : ℝ} (hx : |x| ≤ 1) :
    χ.fδ 1 x = 0 := by
  rw [Cutoff.fδ, div_one, χ.zero x hx, zero_div]

theorem fδ_one_eq_inv_of_two_le (χ : Cutoff) {x : ℝ} (hx : 2 ≤ x) :
    χ.fδ 1 x = x⁻¹ := by
  have habs : 2 ≤ |x| := by rw [abs_of_nonneg (by linarith)]; exact hx
  rw [Cutoff.fδ, div_one, χ.one x habs, one_div]

/-- `deriv (χ.fδ 1) 1 = 0` by continuity of `deriv (χ.fδ 1)` from `(0, 1)`, where `χ.fδ 1 = 0`. -/
theorem deriv_fδ_one_eq_zero (χ : Cutoff) : deriv (χ.fδ 1) 1 = 0 := by
  have hs := ImbrieModel.AE.Kernel.unit_smooth χ
  have h1s : ContDiff ℝ (⊤ : ℕ∞) (deriv (χ.fδ 1)) := (contDiff_infty_iff_deriv.mp hs).2
  have hzero_on : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (χ.fδ 1) x = 0 := by
    intro x hx
    have hev : χ.fδ 1 =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact fδ_one_eq_zero_of_abs_le χ (abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩)
    exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).deriv
  have hne : (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; norm_num)
  have ht1 : Filter.Tendsto (deriv (χ.fδ 1)) (nhdsWithin 1 (Set.Ioo 0 1))
      (𝓝 (deriv (χ.fδ 1) 1)) :=
    (h1s.continuous.tendsto 1).mono_left nhdsWithin_le_nhds
  have ht0 : Filter.Tendsto (deriv (χ.fδ 1)) (nhdsWithin 1 (Set.Ioo 0 1)) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.mpr
      (Filter.Eventually.of_forall fun x hx => (hzero_on x hx).symm))
  exact tendsto_nhds_unique ht1 ht0

/-- First MVT step: `∃ ξ ∈ (1, 2), deriv (χ.fδ 1) ξ = 1 / 2`. -/
theorem exists_deriv_fδ_eq_half (χ : Cutoff) :
    ∃ ξ ∈ Set.Ioo (1 : ℝ) 2, deriv (χ.fδ 1) ξ = 1 / 2 := by
  have hs := ImbrieModel.AE.Kernel.unit_smooth χ
  have hdf : Differentiable ℝ (χ.fδ 1) := hs.differentiable (by simp)
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (χ.fδ 1) (by norm_num : (1 : ℝ) < 2)
    hdf.continuous.continuousOn hdf.differentiableOn
  refine ⟨ξ, hξ, ?_⟩
  rw [hslope, fδ_one_eq_inv_of_two_le χ le_rfl,
    fδ_one_eq_zero_of_abs_le χ (by norm_num)]
  norm_num

/-- Second MVT step: `∃ η ∈ (1, 2), 1 / 2 < deriv (deriv (χ.fδ 1)) η`. -/
theorem exists_deriv2_fδ_gt_half (χ : Cutoff) :
    ∃ η ∈ Set.Ioo (1 : ℝ) 2, 1 / 2 < deriv (deriv (χ.fδ 1)) η := by
  have hs := ImbrieModel.AE.Kernel.unit_smooth χ
  have h1s : ContDiff ℝ (⊤ : ℕ∞) (deriv (χ.fδ 1)) := (contDiff_infty_iff_deriv.mp hs).2
  have hdd : Differentiable ℝ (deriv (χ.fδ 1)) := h1s.differentiable (by simp)
  obtain ⟨ξ, hξ, hdξ⟩ := exists_deriv_fδ_eq_half χ
  obtain ⟨η, hη, hslope⟩ := exists_deriv_eq_slope (deriv (χ.fδ 1)) hξ.1
    hdd.continuous.continuousOn hdd.differentiableOn
  refine ⟨η, ⟨hη.1, hη.2.trans hξ.2⟩, ?_⟩
  rw [hslope, hdξ, deriv_fδ_one_eq_zero χ, sub_zero]
  have hpos : 0 < ξ - 1 := by linarith [hξ.1]
  have hlt : ξ - 1 < 1 := by linarith [hξ.2]
  rw [lt_div_iff₀ hpos]
  linarith

/-- Universal lower bound on the second Fourier moment: `1 / 2 < c2 χ` for every `χ : Cutoff`. -/
theorem half_lt_c2 (χ : Cutoff) : 1 / 2 < c2 χ := by
  obtain ⟨η, -, hdη⟩ := exists_deriv2_fδ_gt_half χ
  have hr := congrArg norm (rep2 χ η)
  rw [Complex.norm_real, Real.norm_eq_abs] at hr
  have hle : |deriv (deriv (χ.fδ 1)) η| ≤ c2 χ := by
    calc |deriv (deriv (χ.fδ 1)) η|
        = ‖∫ t : ℝ, (-((t : ℂ) ^ 2) * kχ χ t) * cexp (I * t * η)‖ := hr
      _ ≤ ∫ t : ℝ, ‖(-((t : ℂ) ^ 2) * kχ χ t) * cexp (I * t * η)‖ :=
          norm_integral_le_integral_norm _
      _ = c2 χ := by
          unfold c2
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          dsimp only
          rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            cexp_I_mul_norm, mul_one, sq_abs]
  exact hdη.trans_le ((le_abs_self _).trans hle)

/-- For every `χ : Cutoff`, `4 < Ksh χ`. -/
theorem four_lt_Ksh (χ : Cutoff) : 4 < Ksh χ := by
  have hc2 := half_lt_c2 χ
  have hle : 8 * c2 χ ≤ Ksh χ := (le_max_right _ _).trans (le_max_right _ _)
  linarith

end PZ
