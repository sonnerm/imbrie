import imbrie.QPConstExCut
import imbrie.QPPrePrice

/-! # QPConstExPre · package CONST: the conditions of `QPPre.pre_price` (row 10.26) and of T1A's `C_dim`

Round QA, package CONST, log `QP_CONST_log.md`. The prefix price `QPPre.pre_price` asks, at every `γ`
of the range: `0 ≤ τ_0` (prefix's), `0 < ε`, `0 ≤ λ`, `a_pre ≤ a_0`, `2 ≤ a_0`, `hsoft`
(`2ρτ_0 ≤ ½e^{−(λ+3)a_0}` at the prefix's `τ_0 = (F.n γ).τ0`, which is the same `τ_0` as the gate's
`F.bp.τ0` here) and `hgap` (CP2 (7.2) = IZC row 10.26: `N_pre(a_0) ρ t_pre ≤ ½e^{−(λ+3)a_0}`,
`t_pre = 2√(3a_0+1) ε^{κ_pre}`), an upper bound on `ε`:

    ε ≤ e26 ρ_0 := (e^{−(λ+3)a_0} / (44 (N_pre(40)+1)(ρ_0+1)))^{1/κ_pre}.

`FP ρ_0 := FTc ρ_0 (e26 ρ_0)` is the family with this extra cutoff; `pre_conds` gives all seven
conditions on its range. T1A's `BoxBound.Cdim_ge` with `C_seed = 144978` (T\*) is `Cdim_ge`
(`3·144978 + 1 = 434935 = C_dim`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal

namespace QPConstEx

open ImbrieModel

/-- The right side of `hgap` at `a_0 = 40`. -/
def E26 : ℝ := Real.exp (-(lamT + 3) * (aT 1 : ℝ))

/-- `y = E/(44(N_pre+1)(ρ_0+1))`: the bound on `ε^{κ_pre}`. -/
def y26 (ρ0 : ℝ≥0) : ℝ := E26 / (44 * ((QPPre.Npre 40 : ℝ) + 1) * ((ρ0 : ℝ) + 1))

theorem y26_pos (ρ0 : ℝ≥0) : 0 < y26 ρ0 := by
  unfold y26 E26; have := ρ0.2; positivity

/-- **The row-10.26 cutoff** `ε ≤ y^{1/κ_pre}`. -/
def e26 (ρ0 : ℝ≥0) : ℝ := y26 ρ0 ^ κT⁻¹

theorem e26_pos (ρ0 : ℝ≥0) : 0 < e26 ρ0 := Real.rpow_pos_of_pos (y26_pos ρ0) _

/-- **The family with the prefix-price cutoff.** -/
def FP (ρ0 : ℝ≥0) : QPRun.RuleFam := FTc ρ0 (e26 ρ0)

theorem sqrt121 : Real.sqrt (3 * ((aT 1 : ℕ) : ℝ) + 1) = 11 := by
  rw [show (3 * ((aT 1 : ℕ) : ℝ) + 1) = 11 ^ 2 by norm_num [aT]]
  exact Real.sqrt_sq (by norm_num)

/-- **The seven conditions of `QPPre.pre_price`** on the range of `FP ρ_0`, for every law with
density bound `≤ ρ_0`. -/
theorem pre_conds (ρ0 : ℝ≥0) (P : DisorderLaw) (hρ : P.densityBound ≤ ρ0) {γ : ℝ}
    (hγ : (FP ρ0).InRange γ) :
    0 ≤ ((FP ρ0).n γ).τ0 ∧ 0 < ((FP ρ0).n γ).ε ∧ 0 ≤ lamT ∧
    ((FP ρ0).P γ).a 0 ≤ ((FP ρ0).P γ).a 1 ∧ 2 ≤ ((FP ρ0).P γ).a 1 ∧
    2 * (P.densityBound : ℝ) * ((FP ρ0).n γ).τ0 ≤
      Real.exp (-(lamT + 3) * ((FP ρ0).P γ).a 1) / 2 ∧
    (QPPre.Npre (((FP ρ0).P γ).a 1) : ℝ) * ((P.densityBound : ℝ) * QPPre.tpre (FP ρ0) γ) ≤
      Real.exp (-(lamT + 3) * ((FP ρ0).P γ).a 1) / 2 := by
  have hε0 : 0 < epsOf γ := epsOf_pos hγ.1
  have hρ' : (P.densityBound : ℝ) ≤ ρ0 := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) ≤ P.densityBound := P.densityBound.2
  refine ⟨(τT_pos ρ0).le, hε0, lamT_pos.le, by show aT 0 ≤ aT 1; simp [aT],
    by show 2 ≤ aT 1; simp [aT], mask_le ρ0 hρ', ?_⟩
  -- `ε^{κ} ≤ y`
  have hεx : epsOf γ < e26 ρ0 := eps_lt_x (e26_pos ρ0) hγ
  have hy := y26_pos ρ0
  have hκ : epsOf γ ^ κT ≤ y26 ρ0 := by
    have h1 := Real.rpow_le_rpow hε0.le hεx.le κT_pos.le
    rwa [e26, Real.rpow_inv_rpow hy.le κT_pos.ne'] at h1
  show (QPPre.Npre (aT 1) : ℝ) * ((P.densityBound : ℝ) *
      (2 * Real.sqrt (3 * ((aT 1 : ℕ) : ℝ) + 1) * epsOf γ ^ κT)) ≤ E26 / 2
  rw [sqrt121]
  have hN : (0 : ℝ) ≤ (QPPre.Npre (aT 1) : ℝ) := Nat.cast_nonneg _
  have hN40 : (QPPre.Npre (aT 1) : ℝ) = (QPPre.Npre 40 : ℝ) := rfl
  have hk0 : 0 ≤ epsOf γ ^ κT := (Real.rpow_pos_of_pos hε0 _).le
  have hE : 0 < E26 := Real.exp_pos _
  have hyE : 44 * ((QPPre.Npre 40 : ℝ) + 1) * ((ρ0 : ℝ) + 1) * y26 ρ0 = E26 := by
    unfold y26; field_simp
  rw [hN40]
  have hρ1 : (P.densityBound : ℝ) ≤ (ρ0 : ℝ) + 1 := by linarith
  have h1 : (QPPre.Npre 40 : ℝ) * ((P.densityBound : ℝ) * (2 * 11 * epsOf γ ^ κT)) ≤
      ((QPPre.Npre 40 : ℝ) + 1) * (((ρ0 : ℝ) + 1) * (2 * 11 * y26 ρ0)) := by
    rw [hN40] at hN
    gcongr
    linarith
  have h2 : ((QPPre.Npre 40 : ℝ) + 1) * (((ρ0 : ℝ) + 1) * (2 * 11 * y26 ρ0)) = E26 / 2 := by
    rw [← hyE]; ring
  linarith

/-- T1A's `BoxBound.Cdim_ge` at `C_seed = 144978` (T\*): `3 C_seed + 1 = 434935 = C_dim`. -/
theorem Cdim_ge (ρ0 : ℝ≥0) (εx : ℝ) : 3 * ((144978 : ℕ) : ℝ) + 1 ≤ (FTc ρ0 εx).Cdim := by
  show 3 * ((144978 : ℕ) : ℝ) + 1 ≤ 434935; norm_num

end QPConstEx
