import imbrie.QPBXTCCresB

/-! # QPBXTCCresFin · `CresConst` by construction; SPINE, COINC, TREE-LINK with no residual

Round QA (2026-12-08). `QPConstEx.θT` now carries the absorbing term `θcT = 1/(32 K_sh M_res)`
(`QPConstExRule`, change approved by Michael on 2026-12-08; scoping in `QP_TCCRES_log.md`). Hence
`QPBXTCCoinc.CresConst` holds with no hypothesis (`cresConst`), and with the proved
`QPBXTCFloor.pendFloorStmt_F3` the fields `SpineStmt`, `CoincStmt` and TREE-LINK at `cutYO` hold at
`F3` for every `γ` in range (`spine_F3`, `coinc_F3`, `treeLink_F3O`). `QPBXTCFloor.CresBounds` is no
longer needed. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QPBXTCCresFin

open QPBXTCCres

theorem θT_le_θc : QPConstEx.θT ≤ θc :=
  (min_le_left _ _).trans (min_le_right _ _)

theorem CresT_le : QPConstEx.CresT ≤ Mres :=
  max_le_max (cresOf_le QPConstEx.θT_pos.le QPConstEx.θT_le_small) le_rfl

/-- **`CresConst`, unconditionally**: `486 C_res (K_sh θT)² ≤ 486/(1024 M) < 1`. -/
theorem cresConst : QPBXTCCoinc.CresConst := by
  unfold QPBXTCCoinc.CresConst
  have hK := PX.SL.KshS_pos
  have hM := four_le_Mres
  have hx : PX.SL.KshS * QPConstEx.θT ≤ 1 / (32 * Mres) := by
    calc PX.SL.KshS * QPConstEx.θT ≤ PX.SL.KshS * θc := by gcongr; exact θT_le_θc
      _ = 1 / (32 * Mres) := by unfold θc; field_simp
  have hx0 : 0 ≤ PX.SL.KshS * QPConstEx.θT := by have := QPConstEx.θT_pos; positivity
  have hx2 : (PX.SL.KshS * QPConstEx.θT) ^ 2 ≤ (1 / (32 * Mres)) ^ 2 :=
    pow_le_pow_left₀ hx0 hx 2
  have hC := CresT_le
  have hC0 : 0 ≤ QPConstEx.CresT := le_trans (by norm_num) QPConstEx.CresT_ge_two
  calc 486 * QPConstEx.CresT * (PX.SL.KshS * QPConstEx.θT) ^ 2
      ≤ 486 * Mres * (1 / (32 * Mres)) ^ 2 := by gcongr
    _ = 486 / (1024 * Mres) := by field_simp; ring
    _ < 1 := by rw [div_lt_one (by positivity)]; nlinarith

section F3
variable {Pd : DisorderLaw} {q : QXFinal3.Par}

/-- **`SpineStmt` at `F3`**, every `γ` in range, no residual. -/
theorem spine_F3 {γ : ℝ} (hγ : (QXFinal3.F3 Pd q).InRange γ) :
    QPBXTCLink.SpineStmt (QXFinal3.F3 Pd q) γ :=
  QPBXTCFloor.spine_F3_cres cresConst hγ

/-- **`CoincStmt` at `F3`**, every `γ` in range and every `θ`, no residual. -/
theorem coinc_F3 {γ : ℝ} (hγ : (QXFinal3.F3 Pd q).InRange γ) (θ : ℝ) :
    QPBXTCLink.CoincStmt (QXFinal3.F3 Pd q) γ θ :=
  QPBXTCFloor.coinc_F3_cres cresConst hγ θ

/-- **TREE-LINK at `F3`, `cutYO`, `θ = 2/3`**, no residual. -/
theorem treeLink_F3O {γ : ℝ} (hγ : (QXFinal3.F3 Pd q).InRange γ) :
    QPBXTCLink.TreeLinkStmtCO (QXFinal3.F3 Pd q) γ (2 / 3) :=
  QPBXTCFloor.treeLink_F3O_cres cresConst hγ

end F3

end QPBXTCCresFin

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPBXTCCresFin
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {Pd : DisorderLaw} {q : QXFinal3.Par}

theorem spine_F3g {γ : ℝ} (hγ : (QXFinal3.F3g Crec Pd q).InRange γ) :
    QPBXTCLink.SpineStmt (QXFinal3.F3g Crec Pd q) γ :=
  QPBXTCFloor.spine_F3_cresg cresConst hγ

theorem coinc_F3g {γ : ℝ} (hγ : (QXFinal3.F3g Crec Pd q).InRange γ) (θ : ℝ) :
    QPBXTCLink.CoincStmt (QXFinal3.F3g Crec Pd q) γ θ :=
  QPBXTCFloor.coinc_F3_cresg cresConst hγ θ

theorem treeLink_F3Og {γ : ℝ} (hγ : (QXFinal3.F3g Crec Pd q).InRange γ) :
    QPBXTCLink.TreeLinkStmtCO (QXFinal3.F3g Crec Pd q) γ (2 / 3) :=
  QPBXTCFloor.treeLink_F3O_cresg cresConst hγ

end QPBXTCCresFin
