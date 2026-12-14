import imbrie.QPBXTCFloorConst

/-! # QPBXTCCresB · Route B for `CresConst`: a `θ` that absorbs `C_res` by construction

Round QA (2026-12-08), log `QP_TCCRES_log.md`. **Feasibility demonstration only**: nothing here
changes `QPConstEx.θT`; this file defines the proposed replacement `θT'` and proves for it

* the analogue of `QPBXTCCoinc.CresConst` **with no hypothesis** (`cresConst'`), and
* every fact about `θT` that a consumer outside `QPConstExRule` uses: `θT' > 0`, `θT' ≤ θ_0`
  (`RunInst.θ0 = 10^{−12}`), and `θT' ≤ Count.theta0 KbT` **by the same proof term
  `min_le_right _ _`** that `QPConstExLegal.PT_small`, `QPBXTCCoinc.twoKDδ_F3`,
  `QPBXTCCoincOrig` and `QPBXTCFloor.cresConst_of` use (`theta0_le'`).

The extra term is `θ_c = 1/(32 K_sh M)` with the `θ`-free majorant
`M = max(4 + 128·27·183³·K_sh, C_lo/16) ≥ C_res` (valid for every `θ ≤ 1/64`, by `Xi_le` and
`cplus_le`). No circularity: `M` reads neither `θ` nor `C_res`. Then
`486 C_res (K_sh θ)² ≤ 486 M/(1024 M²) < 1`. The proposed edit of `QPConstExRule` is

    def θT : ℝ := min (min RunInst.θ0 θc) (Count.theta0 KbT)

(nesting chosen so that `min_le_right _ _ : θT ≤ Count.theta0 KbT` still typechecks verbatim). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QPBXTCCres

/-- `C_lo = AHMultiplier.cost (residualBump Cutoff.witness)`. -/
abbrev Clo : ℝ := AHMultiplier.cost (AHMultiplier.residualBump Birth.Stage.Cutoff.witness)

theorem Clo_nonneg : 0 ≤ Clo := MeasureTheory.integral_nonneg fun _ => norm_nonneg _

/-- The `θ`-free majorant of `C_res`. -/
def Mres : ℝ := max (4 + 128 * 27 * 183 ^ 3 * PX.SL.KshS) (Clo / 16)

theorem four_le_Mres : 4 ≤ Mres := by
  have := PX.SL.KshS_pos
  exact le_trans (by nlinarith) (le_max_left _ _)

/-- The absorbing term `θ_c = 1/(32 K_sh M)`. -/
def θc : ℝ := 1 / (32 * PX.SL.KshS * Mres)

theorem θc_pos : 0 < θc := by
  have := PX.SL.KshS_pos; have := four_le_Mres
  unfold θc; positivity

/-- **The proposed `θT`.** -/
def θT' : ℝ := min (min RunInst.θ0 θc) (Count.theta0 QPConstEx.KbT)

theorem θT'_pos : 0 < θT' := by
  unfold θT' Count.theta0 QPConstEx.KbT
  refine lt_min (lt_min RunInst.θ0_pos θc_pos) ?_
  have := PX.SL.KshS_pos
  positivity

theorem θT'_le : θT' ≤ RunInst.θ0 := (min_le_left _ _).trans (min_le_left _ _)

theorem θT'_le_small : θT' ≤ 1 / 10 ^ 12 := θT'_le

theorem θT'_lt_one : θT' < 1 := θT'_le.trans_lt RunInst.θ0_lt

theorem θT'_le_θc : θT' ≤ θc := (min_le_left _ _).trans (min_le_right _ _)

/-- The consumers' proof term, verbatim. -/
theorem theta0_le' : θT' ≤ Count.theta0 QPConstEx.KbT := min_le_right _ _

/-- Also with `KT` (as `QPConstExLegal.PT_small` uses it; `theta0` does not read `C_res`). -/
theorem theta0_KT_le' : θT' ≤ Count.theta0 QPConstEx.KT := min_le_right _ _

/-- `C_res` at the new `θ` (same formula as `QPConstEx.CresT`). -/
def CresT' : ℝ := max (Count.CresOf QPConstEx.KbT θT') (Clo / 16)

/-- **`CresOf ≤ 4 + 128·27·183³ K_sh` for every `0 ≤ θ ≤ 10^{−12}`** (no bound on `K_sh`). -/
theorem cresOf_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 10 ^ 12) :
    Count.CresOf QPConstEx.KbT θ ≤ 4 + 128 * 27 * 183 ^ 3 * PX.SL.KshS := by
  have hKs := PX.SL.KshS_pos
  have h64 : θ ≤ 1 / 64 := h1.trans (by norm_num)
  have hXi : Count.Xi θ ≤ 4 := Count.Xi_le h0 h64
  have hXi0 : 0 ≤ Count.Xi θ := tsum_nonneg fun _ => by positivity
  have hcp : Count.cplus QPConstEx.KbT θ ≤ 1 := by
    have := QPBXTCFloor.cplus_le h0 h64
    have : 367 * (64 * θ) ≤ 1 := by nlinarith
    linarith
  have hY : Count.Yc QPConstEx.KbT θ ≤ 8 * 27 * 183 ^ 3 * PX.SL.KshS := by
    have e : Count.Yc QPConstEx.KbT θ = 2 * PX.SL.KshS * 27 * 183 ^ 3 * Count.Xi θ := by
      simp [Count.Yc, QPConstEx.KbT]
    rw [e]; nlinarith
  have hY0 : 0 ≤ Count.Yc QPConstEx.KbT θ := by
    unfold Count.Yc QPConstEx.KbT; simp only; positivity
  unfold Count.CresOf
  have : 2 * Count.Yc QPConstEx.KbT θ * (6 + 2 * Count.cplus QPConstEx.KbT θ) ≤
      2 * (8 * 27 * 183 ^ 3 * PX.SL.KshS) * 8 := by
    have hcp0 : 0 ≤ Count.cplus QPConstEx.KbT θ :=
      tsum_nonneg fun _ => by unfold QPConstEx.KbT; positivity
    gcongr
    linarith
  linarith

/-- `C_res(θT') ≤ M`. -/
theorem CresT'_le : CresT' ≤ Mres :=
  max_le_max (cresOf_le θT'_pos.le θT'_le_small) le_rfl

theorem CresT'_nonneg : 0 ≤ CresT' :=
  le_trans (div_nonneg Clo_nonneg (by norm_num)) (le_max_right _ _)

/-- **`CresConst` for the proposed `θT'`, unconditionally**:
`486 C_res (K_sh θT')² ≤ 486 M (K_sh θ_c)² = 486/(1024 M) < 1`. -/
theorem cresConst' : 486 * CresT' * (PX.SL.KshS * θT') ^ 2 < 1 := by
  have hK := PX.SL.KshS_pos
  have hM := four_le_Mres
  have hx : PX.SL.KshS * θT' ≤ 1 / (32 * Mres) := by
    calc PX.SL.KshS * θT' ≤ PX.SL.KshS * θc := by gcongr; exact θT'_le_θc
      _ = 1 / (32 * Mres) := by unfold θc; field_simp
  have hx0 : 0 ≤ PX.SL.KshS * θT' := by have := θT'_pos; positivity
  have hx2 : (PX.SL.KshS * θT') ^ 2 ≤ (1 / (32 * Mres)) ^ 2 := pow_le_pow_left₀ hx0 hx 2
  have hC := CresT'_le
  have hC0 := CresT'_nonneg
  calc 486 * CresT' * (PX.SL.KshS * θT') ^ 2 ≤ 486 * Mres * (1 / (32 * Mres)) ^ 2 := by gcongr
    _ = 486 / (1024 * Mres) := by field_simp; ring
    _ < 1 := by rw [div_lt_one (by positivity)]; nlinarith

end QPBXTCCres
