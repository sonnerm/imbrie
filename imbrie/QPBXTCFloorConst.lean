import imbrie.QPBXTCFloorStart
import imbrie.QPBXTCLinkF3

/-! # QPBXTCFloorConst · `CresConst` from two upper bounds on fixed analytic constants

Round QA (2026-12-08), log `QP_TCFLOOR_log.md`.

`CresConst := 486 · C_res · (K_sh θ)² < 1` (`QPBXTCCoincOrig`) at T\*, with
`θ = min(10^{−12}, θ_0)`, `θ_0 = 1/(1024 K_sh · 27 · 183³)`, `C_res = max(CresOf K θ, C_lo/16)`,
`C_lo = AHMultiplier.cost (residualBump Cutoff.witness)` (the Fourier `L¹` norm of `1 − χ`).
`θ` is **not** defined from `C_res`, and the repository has **no upper bound** on `K_sh`
(only `4 < K_sh`, `PZ.four_lt_Ksh`) nor on `C_lo` (only `0 ≤ C_lo`). So `CresConst` is not
provable from the repository as it stands; it follows from

  **`CresBounds`**: `K_sh ≤ 10^9` and `C_lo ≤ 10^{20}`

(`cresConst_of`): `K_sh θ ≤ c := 1/(1024·27·183³) ≈ 5.9·10^{−12}`, `Ξ(θ) ≤ 4`, `c_+ ≤ 1`, so
`CresOf ≤ 4 + 128·27·183³ K_sh` and `486 CresOf c² ≤ 0.36`, `486 (C_lo/16) c² ≤ 0.11`.
(RS's values: `K_sh ≤ 94.568`; `C_lo` is a moderate number for the smooth bump; neither is in Lean.) -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPBXTCLink

namespace QPBXTCFloor

/-- **The two analytic upper bounds** that `CresConst` needs (neither is in the repository). -/
def CresBounds : Prop :=
  PX.SL.KshS ≤ 10 ^ 9 ∧
    AHMultiplier.cost (AHMultiplier.residualBump Birth.Stage.Cutoff.witness) ≤ 10 ^ 20

/-- `c_+ ≤ 367 · 64 θ` for `0 ≤ θ ≤ 1/64` (at `C_ph = 183`). -/
theorem cplus_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 64) :
    Count.cplus QPConstEx.KbT θ ≤ 367 * (64 * θ) := by
  have hr : 32 * θ < 1 := by linarith
  have hg : Summable fun n : ℕ => (32 * θ) ^ (n + 1) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one (by positivity) hr).mul_right (32 * θ)
  have hs : Summable fun n : ℕ => ((n : ℝ) + 2) ^ 5 * θ ^ (n + 1) :=
    Summable.of_nonneg_of_le (fun n => by positivity) (Count.sig5_term_le h0) hg
  have hterm : ∀ j : ℕ, (1 + 2 * ((QPConstEx.KbT.Cph : ℕ) : ℝ) * ((j : ℝ) + 1)) * θ ^ (j + 1) ≤
      367 * (((j : ℝ) + 2) ^ 5 * θ ^ (j + 1)) := by
    intro j
    have hC : ((QPConstEx.KbT.Cph : ℕ) : ℝ) = 183 := by simp [QPConstEx.KbT]
    rw [hC]
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h2 : (1 : ℝ) ≤ (j : ℝ) + 2 := by linarith
    have h5 : (j : ℝ) + 2 ≤ ((j : ℝ) + 2) ^ 5 := le_self_pow₀ h2 (by norm_num)
    have hp : 0 ≤ θ ^ (j + 1) := pow_nonneg h0 _
    have : 1 + 2 * (183 : ℝ) * ((j : ℝ) + 1) ≤ 367 * ((j : ℝ) + 2) ^ 5 := by linarith
    calc (1 + 2 * (183 : ℝ) * ((j : ℝ) + 1)) * θ ^ (j + 1)
        ≤ (367 * ((j : ℝ) + 2) ^ 5) * θ ^ (j + 1) := by gcongr
      _ = 367 * (((j : ℝ) + 2) ^ 5 * θ ^ (j + 1)) := by ring
  have hs' : Summable fun j : ℕ =>
      (1 + 2 * ((QPConstEx.KbT.Cph : ℕ) : ℝ) * ((j : ℝ) + 1)) * θ ^ (j + 1) :=
    Summable.of_nonneg_of_le (fun j => by positivity) hterm (hs.mul_left 367)
  unfold Count.cplus
  calc _ ≤ ∑' j : ℕ, 367 * (((j : ℝ) + 2) ^ 5 * θ ^ (j + 1)) :=
        hs'.tsum_le_tsum hterm (hs.mul_left 367)
    _ = 367 * Count.sig5 θ := by rw [tsum_mul_left]; rfl
    _ ≤ 367 * (64 * θ) := by gcongr; exact Count.sig5_le h0 h1

/-- **`CresConst` from `CresBounds`.** -/
theorem cresConst_of (hb : CresBounds) : QPBXTCCoinc.CresConst := by
  obtain ⟨hK, hL⟩ := hb
  unfold QPBXTCCoinc.CresConst
  set K := PX.SL.KshS
  set θ := QPConstEx.θT
  set c : ℝ := 1 / (1024 * 27 * 183 ^ 3)
  have hKs : 0 < K := PX.SL.KshS_pos
  have hθ0 : 0 < θ := QPConstEx.θT_pos
  have hθs : θ ≤ 1 / 10 ^ 12 := QPConstEx.θT_le_small
  have hθ64 : θ ≤ 1 / 64 := hθs.trans (by norm_num)
  -- `K θ ≤ c`
  have hx : K * θ ≤ c := by
    have hθ : θ ≤ Count.theta0 QPConstEx.KbT := min_le_right _ _
    have hθ0' : Count.theta0 QPConstEx.KbT = 1 / (1024 * K * 27 * 183 ^ 3) := by
      simp [Count.theta0, QPConstEx.KbT, K]
    have := mul_le_mul_of_nonneg_left (hθ.trans hθ0'.le) hKs.le
    calc K * θ ≤ K * (1 / (1024 * K * 27 * 183 ^ 3)) := this
      _ = c := by simp only [c]; field_simp
  have hx0 : 0 ≤ K * θ := by positivity
  have hx2 : (K * θ) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hx0 hx 2
  -- the `CresOf` branch
  have hXi : Count.Xi θ ≤ 4 := Count.Xi_le hθ0.le hθ64
  have hXi0 : 0 ≤ Count.Xi θ := tsum_nonneg fun _ => by positivity
  have hcp : Count.cplus QPConstEx.KbT θ ≤ 1 := by
    have := cplus_le hθ0.le hθ64
    have : 367 * (64 * θ) ≤ 1 := by linarith
    linarith
  have hcp0 : 0 ≤ Count.cplus QPConstEx.KbT θ :=
    tsum_nonneg fun _ => by unfold QPConstEx.KbT; positivity
  have hY : Count.Yc QPConstEx.KbT θ ≤ 8 * 27 * 183 ^ 3 * K := by
    have e : Count.Yc QPConstEx.KbT θ = 2 * K * 27 * 183 ^ 3 * Count.Xi θ := by
      simp [Count.Yc, QPConstEx.KbT, K]
    rw [e]
    have := mul_le_mul_of_nonneg_left hXi (show (0 : ℝ) ≤ 2 * K * 27 * 183 ^ 3 by positivity)
    linarith
  have hY0 : 0 ≤ Count.Yc QPConstEx.KbT θ := by
    unfold Count.Yc QPConstEx.KbT; simp only; positivity
  have hA : Count.CresOf QPConstEx.KbT θ ≤ 4 + 128 * 27 * 183 ^ 3 * 10 ^ 9 := by
    unfold Count.CresOf
    have h1 : 2 * Count.Yc QPConstEx.KbT θ * (6 + 2 * Count.cplus QPConstEx.KbT θ) ≤
        2 * (8 * 27 * 183 ^ 3 * K) * 8 := by gcongr; linarith
    have h2 : 2 * (8 * 27 * 183 ^ 3 * K) * 8 ≤ 128 * 27 * 183 ^ 3 * (10 : ℝ) ^ 9 := by linarith
    linarith
  have hB : AHMultiplier.cost (AHMultiplier.residualBump Birth.Stage.Cutoff.witness) / 16 ≤
      10 ^ 20 / 16 := by linarith
  have hCres : QPConstEx.CresT ≤ (4 + 128 * 27 * 183 ^ 3 * 10 ^ 9) + 10 ^ 20 / 16 :=
    max_le (by linarith) (by linarith)
  have hC0 : 0 ≤ QPConstEx.CresT := le_trans (by norm_num) QPConstEx.CresT_ge_two
  calc 486 * QPConstEx.CresT * (K * θ) ^ 2 ≤
        486 * ((4 + 128 * 27 * 183 ^ 3 * 10 ^ 9) + 10 ^ 20 / 16) * c ^ 2 := by gcongr
    _ < 1 := by simp only [c]; norm_num

section F3
variable {Pd : DisorderLaw} {q : QXFinal3.Par}

/-- **TREE-LINK at `F3`, `cutYO`, `θ = 2/3`**, from the two analytic bounds. -/
theorem treeLink_F3O_bounds (hb : CresBounds) {γ : ℝ} (hγ : (QXFinal3.F3 Pd q).InRange γ) :
    TreeLinkStmtCO (QXFinal3.F3 Pd q) γ (2 / 3) :=
  treeLink_F3O_cres (cresConst_of hb) hγ

/-- **`SpineStmt` at `F3`** from the two analytic bounds. -/
theorem spine_F3_bounds (hb : CresBounds) {γ : ℝ} (hγ : (QXFinal3.F3 Pd q).InRange γ) :
    SpineStmt (QXFinal3.F3 Pd q) γ :=
  spine_F3_cres (cresConst_of hb) hγ

/-- **`CoincStmt` at `F3`** (every `θ`) from the two analytic bounds. -/
theorem coinc_F3_bounds (hb : CresBounds) {γ : ℝ} (hγ : (QXFinal3.F3 Pd q).InRange γ) (θ : ℝ) :
    CoincStmt (QXFinal3.F3 Pd q) γ θ :=
  coinc_F3_cres (cresConst_of hb) hγ θ

end F3

end QPBXTCFloor
