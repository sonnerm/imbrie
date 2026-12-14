import imbrie.QPT2CatDef
import imbrie.QPRun

/-! # QUCovTriv · Type II growth condition from `rII ≤ 1`

Round QA, work against upstream (2026-12-07), package T2C, assembly half (tag T2Cb).

Retains `r_le_one_of_rII` (used by `QUFinAudTC`). Unused trivial-expansion and `NoRow`
lemmas were archived to `imbrie_attic/_removed_decls/QUCovTriv.lean`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel QPRun QPT2Cat

namespace QUCovTriv

/-- **The growth condition from the price smallness** `r_II = e^{E_cat + E_*} ε^η ≤ 1` (upstream's
`rII_band` gives `≤ e^{−λ}/12`): with legal constants, `C_Σ ≥ 0`, `E_cat ≥ 0`,
`e^C ε^{1−ρ−κC_E} τ₀^{−V} ≤ 1` (since `E_* ≥ s(C + V log(1/τ₀))`, `η/s = 1−ρ−κC_E−κ_BC_Σ`). -/
theorem r_le_one_of_rII (P : DisorderLaw) (T : T2Par) (F : RuleFam) (γ : ℝ)
    (hK : (kOf T F γ).Legal) (hS : 0 ≤ (kOf T F γ).Csig) (hE : 0 ≤ Ecat T)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hII : rII P T F γ ≤ 1) :
    Real.exp (kOf T F γ).C * (F.P γ).ε ^ (1 - (kOf T F γ).ρ - (kOf T F γ).κ * (kOf T F γ).CE) *
      (kOf T F γ).τ0 ^ (-(kOf T F γ).V) ≤ 1 := by
  set K := kOf T F γ with hKdef
  set ε := (F.P γ).ε
  have hGH : (0 : ℝ) < K.GH := by exact_mod_cast hK.GH_pos
  have hs : 0 < K.s := by unfold QPT2Moment.Consts.s; positivity
  have hτ := hK.τ0_pos
  set X := K.C + K.V * (-Real.log K.τ0) with hX
  -- the other terms of `E_*` are nonnegative
  have hKm : 0 ≤ Real.log K.Km := Real.log_nonneg (le_max_left _ _)
  have hKJ : 0 ≤ K.KJ := by
    unfold QPT2Moment.Consts.KJ
    exact div_nonneg (by norm_num) (by linarith [hK.ηJ_lt])
  have hlog2 : 0 ≤ Real.log (2 + 6 * K.KJ) := Real.log_nonneg (by linarith)
  have hlogr : 0 ≤ Real.log (max 1 (2 * (P.densityBound : ℝ))) := Real.log_nonneg (le_max_left _ _)
  have hEs : K.s * X ≤ Ecat T + K.Estar P := by
    unfold QPT2Moment.Consts.Estar
    have h1 : 0 ≤ K.Cκ * Real.log (max 1 (2 * (P.densityBound : ℝ))) :=
      mul_nonneg hK.Cκ_nonneg hlogr
    have h2 : 0 ≤ K.V * Real.log (2 + 6 * K.KJ) := mul_nonneg hK.V_nonneg hlog2
    have h3 : 0 ≤ K.s * (K.V * Real.log K.Km + K.Csig) :=
      mul_nonneg hs.le (add_nonneg (mul_nonneg hK.V_nonneg hKm) hS)
    have h4 : K.s * X + K.s * (K.V * Real.log K.Km + K.Csig) =
        K.s * (K.C + K.V * Real.log K.Km + K.V * (-Real.log K.τ0) + K.Csig) := by
      rw [hX]; ring
    linarith
  -- `e^{sX} ε^η ≤ r_II ≤ 1`
  have hy : Real.exp (K.s * X) * ε ^ K.η ≤ 1 := by
    refine le_trans ?_ hII
    unfold rII
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hEs) (Real.rpow_nonneg hε0.le _)
  have hy0 : 0 ≤ Real.exp (K.s * X) * ε ^ K.η :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hε0.le _)
  -- raise to the power `1/s`
  have hp := Real.rpow_le_one hy0 hy (inv_nonneg.mpr hs.le)
  rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hε0.le _), ← Real.exp_mul,
    ← Real.rpow_mul hε0.le] at hp
  have hsX : K.s * X * K.s⁻¹ = X := by field_simp
  have hη : K.η * K.s⁻¹ = 1 - K.ρ - K.κ * K.CE - K.κB * K.Csig := by
    unfold QPT2Moment.Consts.η; field_simp
  rw [hsX, hη] at hp
  -- `e^X = e^C τ₀^{−V}` and `ε^{1−ρ−κC_E} ≤ ε^{1−ρ−κC_E−κ_BC_Σ}`
  have hexpX : Real.exp X = Real.exp K.C * K.τ0 ^ (-K.V) := by
    rw [hX, Real.exp_add, Real.rpow_def_of_pos hτ]
    congr 1; ring_nf
  have hmono : ε ^ (1 - K.ρ - K.κ * K.CE) ≤ ε ^ (1 - K.ρ - K.κ * K.CE - K.κB * K.Csig) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1
      (by have := mul_nonneg hK.κB_nonneg hS; linarith)
  calc Real.exp K.C * ε ^ (1 - K.ρ - K.κ * K.CE) * K.τ0 ^ (-K.V)
      = Real.exp X * ε ^ (1 - K.ρ - K.κ * K.CE) := by rw [hexpX]; ring
    _ ≤ Real.exp X * ε ^ (1 - K.ρ - K.κ * K.CE - K.κB * K.Csig) :=
        mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
    _ ≤ 1 := hp

end QUCovTriv
