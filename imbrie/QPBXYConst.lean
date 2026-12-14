import imbrie.QUY2Iface
import imbrie.QUY2Erase

/-! # QPBXYConst · the constants of Y at T\* (design round Y-D)

Work order `BX_workorder4_y.md` §5. The T\* values of CP2-B (4.2), (9.1) as Lean definitions
(`kT : QUY2Erase.YConsts`), and the constant rows of Y and FIBER, checked by `norm_num`.

Values (`numerics/i1z_cfull_eval.txt`, "CONSTANTS of T\*", re-evaluated in this round with 40-digit
arithmetic, `BX_workorder4_y.md` §5): `θ = 2/3`, `C_θ = 1/(1−θ) = 3`, `H_c = 1`, `a₀ = 40`,
`n₀ = max(16C_θ(H_c+2), a₀) = 144`, `q₋ = 17/10`, `q₊ = 19/10`, `C_A = q₊ + 2 = 39/10`,
`β′ = 19/20`, `C_ch = C_A/β′ = 78/19`, `H_bin = 3(a₀ + 1 + ⌈log(2C_A)/log q₋⌉) = 135`,
`P₀ = 2H_bin = 270`, `q₀ = 1/20`, `C_G = 1/q₋ + 2.02·10⁻¹³ ≤ 10/17 + 10⁻¹²`, and the short-endpoint
term `C_short C_pack C_range / A = 1246.0953 ≤ 1246.2` (`T₀ = 23782272`, `C_short = 4.74196·10¹¹`,
`C_pack = 26.51179`, `C_R = 991185.12`, `A = 10¹⁶`). Every value is exact or a rational upper bound,
in the admissible direction (`CE` is monotone in each field). -/

set_option autoImplicit false

noncomputable section

namespace QPBXY

open QUY2Erase

/-- **Y's constants at T\*** (CP2-B (4.2), (9.1)). -/
def kT : YConsts where
  n0 := 144
  P0 := 270
  Cch := 78 / 19
  q0 := 1 / 20
  CA := 39 / 10
  CG := 10 / 17 + 1 / 10 ^ 12
  Cθ := 3
  Bsh := 12462 / 10

/-- **`hCE`: `C_E(k_T, V) ≤ 34263` at `V = 317/266`** (`34262.84`; the exact T\* value is
`34262.735`). -/
theorem CE_kT_le : CE kT QPConstEx.VT2 ≤ QPConstEx.CET2 := by
  norm_num [CE, kT, QPConstEx.VT2, QPConstEx.CET2]

/-- QUY2's constant rows at `k_T` (`V_T ≤ V`, `C_E(k_T, V_T) ≤ C_E`). -/
theorem const_rows_kT : QUY2Count.VcT ≤ QPConstEx.VT2 ∧ CE kT QUY2Count.VcT ≤ QPConstEx.CET2 :=
  QUY2Iface.const_rows kT CE_kT_le

/-- **FIBER's `ρ` row**: `W ≤ (2/θ)Δ ≤ 3q₀ n = (3/20) n` (QUY1 at `θ = 2/3`) plus the prefix loss
`κ_s n`, `κ_s = 2·10⁻⁵ ≥ κ_pre + log(1/τ₀)/log(1/ε₀) = 1.12·10⁻⁵`: `ρ_w ≤ ρ = 9/25`. -/
def ρwT : ℝ := 3 / 20 + 2 / 10 ^ 5

theorem rho_row : ρwT ≤ QPConstEx.ρT2 := by norm_num [ρwT, QPConstEx.ρT2]

/-- **FIBER's `C` row**: `C_w ≤ C_bx = C_T2/2 = 5·10⁵`, with
`C_w = C_v log K + V_c log C_χ + C_pre + log 2`, `C_v ≤ 2`, `V_c ≤ 2`: enough if
`log K, log C_χ ≤ 10⁵` and `C_pre ≤ 10⁴` (`39·log(8e¹²) = 549.1`). -/
theorem C_row (lK lχ Cpre : ℝ) (hK : lK ≤ 10 ^ 5) (hχ : lχ ≤ 10 ^ 5) (hp : Cpre ≤ 10 ^ 4) :
    2 * lK + 2 * lχ + Cpre + 1 ≤ QPConstEx.CT2 / 2 := by
  norm_num [QPConstEx.CT2]
  linarith

/-! ## QRPC: Y's constants at a constant record (`QR_PC_log.md`) -/

/-- `kT` at a constant record (`B_sh := Crec.Bsh`); `kT = kTg ConstRec.old` definitionally. -/
def kTg (Crec : QRPC.ConstRec) : YConsts := { kT with Bsh := Crec.Bsh }

example : kTg QRPC.ConstRec.old = kT := rfl

theorem CE_kTg_eq (Crec : QRPC.ConstRec) : CE (kTg Crec) QPConstEx.VT2 = QRPC.CEyBase + Crec.Bsh := by
  simp only [CE, kTg, kT, QPConstEx.VT2, QRPC.CEyBase]; push_cast; ring

/-- **`hCE` at a constant record**: `C_E(kTg C, V) ≤ C.CE` (the field `Adm.CE_kT_le`). -/
theorem CE_kTg_le {Crec : QRPC.ConstRec} [QRPC.Adm Crec] : CE (kTg Crec) QPConstEx.VT2 ≤ Crec.CE := by
  rw [CE_kTg_eq]; exact QRPC.Adm.CE_kT_le

end QPBXY
