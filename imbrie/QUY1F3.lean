import imbrie.QXFinal3

/-! # QUY1F3 · parameter facts and CP2-B constant row at the assembly family (`QXFinal3.F3`, constants T\*)

Round QA, work against upstream (2026-12-07), target `QUY1`. Log: `imbrie/QU_Y1_log.md`.

At `F3 P q` (rule parameters `QPConstEx.PT ε`: `s = 3`, `β = 39/40`, `k_c = 1`, `a_1 = 40`):
* `P_F3`, `kc_F3`, `s_F3`, `beta_F3` (and generic `P_F3g`, `kc_F3g`, `s_F3g`, `beta_F3g`);
* `rho_row_F3` : `goal4_of_iface`'s constant row `(4 + 2/θ) q₀ + 2 C_G/(3 a₀) ≤ ρ` at these values:
  `7/20 ≤ 9/25 = ρT2`. -/

set_option autoImplicit false

noncomputable section
open ImbrieModel

namespace QUY1F3

/-- The rule parameters of `F3` at `γ` are `PT (epsOf γ)`. -/
theorem P_F3 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    (QXFinal3.F3 P q).P γ = QPConstEx.PT (QPConstEx.epsOf γ) := rfl

theorem kc_F3 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) : ((QXFinal3.F3 P q).P γ).kc ≤ 1 := by
  rw [P_F3, QPConstEx.PT_kc]

theorem s_F3 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) : 3 ≤ ((QXFinal3.F3 P q).P γ).s := by
  rw [P_F3]; exact le_refl 3

/-- `(β − β′) a_1 = (39/40 − 19/20)·40 = 1`. -/
theorem beta_F3 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    1 ≤ (((QXFinal3.F3 P q).P γ).β - 19 / 20) * ((QXFinal3.F3 P q).P γ).a 1 := by
  rw [P_F3]
  show 1 ≤ ((39 / 40 : ℝ) - 19 / 20) * ((QPConstEx.aT 1 : ℕ) : ℝ)
  rw [QPConstEx.aT_one]
  norm_num

/-- **The constant row of `goal4_of_iface` for (3.1) at T\***: `(4 + 2/θ) q₀ + 2 C_G/(3 a₀) ≤ ρ` at
`θ = 2/3`, `q₀ = 1/20`, `C_G = 0`, `a₀ = 40`, `ρ = ρT2 = 9/25` (`7/20 ≤ 9/25`). -/
theorem rho_row_F3 : (4 + 2 / (2 / 3 : ℝ)) * (1 / 20) + 2 * 0 / (3 * 40) ≤ QPConstEx.ρT2 := by
  norm_num [QPConstEx.ρT2]

end QUY1F3

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QUY1F3
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem P_F3g (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    (QXFinal3.F3g Crec P q).P γ = QPConstEx.PT (QPConstEx.epsOf γ) := rfl

theorem kc_F3g (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) : ((QXFinal3.F3g Crec P q).P γ).kc ≤ 1 := by
  rw [P_F3g (Crec := Crec), QPConstEx.PT_kc]

theorem s_F3g (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) : 3 ≤ ((QXFinal3.F3g Crec P q).P γ).s := by
  rw [P_F3g (Crec := Crec)]; exact le_refl 3

theorem beta_F3g (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    1 ≤ (((QXFinal3.F3g Crec P q).P γ).β - 19 / 20) * ((QXFinal3.F3g Crec P q).P γ).a 1 := by
  rw [P_F3g (Crec := Crec)]
  show 1 ≤ ((39 / 40 : ℝ) - 19 / 20) * ((QPConstEx.aT 1 : ℕ) : ℝ)
  rw [QPConstEx.aT_one]
  norm_num

end QUY1F3
