import imbrie.QPNumChk
import imbrie.QPGeoFzDef
import imbrie.QPGeoFzRows
import imbrie.QPRun
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCCertP
import imbrie.QPT2CatDef
import imbrie.QPBXTCCertYH
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTCCertY
import imbrie.QPBXTCCertYC
import imbrie.QXFinal3

/-! # QPGeoFzNum · the frozen constants and their numeric side conditions; the frozen bundle `SelInputsFz`

Round 1 of `QA_ROADMAP.md`, item 4 (M10, M13; 2026-12-08). Log: `QP_GEOFZ_log.md`. New file.

**The constants, at every `γ` in the range of `F3 P qStar`** (`ε = (F3 P qStar).P γ).ε`, `κ_B = 1/400000`,
`ℓ = log(1/ε)`):

| constant | value | Lean |
|---|---|---|
| `b̃` | `ε^{1+κ_B}` | `(QUFin.Cs hγ).bt`, `bt_fz` |
| `C_♯` | `2` | `(QUFin.Cs hγ).Cbox` |
| `d*` | `2` | literal (also inside `geo`) |
| `β_B` | `2(1+κ_B)` | `QUFin.βBs P` |
| `c₀`, `cg` | `9/10`, `1` | literal, `geo_cg` |
| `B`, `ρ`, `c₁` | `4`, `1/12`, `14` | `kcNum_fz` |
| `u` | `(2κ_B ℓ + 14)/β`, `β = log(1/b̃)/C_♯ = (1+κ_B)ℓ/2` | `uFz` |
| `v'` | `(κ_B ℓ + 28)/β` | `vFz` |
| `K` | `(κ_B ℓ + 14)/β` | `KFz` |
| `δ₀` | `2 log 12/β` | `δFz` |

`u, v', K, δ₀` are the LEAST values `YThrF3C` allows (they enter `YSlotsR` only as lower bounds on the
distance, so smaller is weaker for Y); all four are in `(0, 1]` (`consts_le_one`).

**Checked here.**
* `yThrF3C_fz`: every field of `YThrF3C` at `geo`, these constants, `c₀ = 9/10` (`4/5 < c₀ ≤ cg = 1`).
* `kcNum_fz`: KC's numeric record (`KCNum`) at `B = 4`, `ρ = 1/12`, `c₁ = 14` and these `u, v', K, δ₀`.
* `ledgOK_fz`: the ledger conditions `LedgOK` (closure of every kind, `frozenRowsJG_of_D`) at `us = 160`,
  `r = 1 + κ_B`, any `lam ≤ 1`, from the ONE inequality `D̄ A ε ≤ 1/4` (C4a).
* `ledgOK_dan`: at Dan's `D̄ = 3/2`, `A = 96·1813(1 + C_res)/τ₀`, `lam = κ_B + 108/10⁶`, CONDITIONAL on
  `CresT ≤ exp(6·10⁷)` (`QPNumChk.C4_DAe`): C4a is the one side condition that is not decided.
* `SelInputsFz`, **`selInputsCG_of_fz`**: the frozen bundle (only the Y class and the leading-part provider are
  left existential) implies `SelInputsCG`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QPGeoFz
open QPBXTCCertP QPT2Cat QPBXTCCertYH QPBXTCLink QPBXTCCertY QPBXTCCertYC QXFinal3

/-! ## 1. The constants -/

/-- `κ_B` of `F3 P qStar`. -/
def κFz (P : DisorderLaw) : ℝ := (F3 P QUConst.qStar).bp.κB

/-- `ℓ = log(1/ε)`. -/
def ellFz (P : DisorderLaw) (γ : ℝ) : ℝ := Real.log (1 / ((F3 P QUConst.qStar).P γ).ε)

/-- `β = log(1/b̃)/C_♯` at `b̃ = QUFin.bs P γ`, `C_♯ = 2`. -/
def betaLog (P : DisorderLaw) (γ : ℝ) : ℝ := Real.log (1 / QUFin.bs P γ) / 2

/-- `u` (KC (3.10), least admissible). -/
def uFz (P : DisorderLaw) (γ : ℝ) : ℝ := (2 * κFz P * ellFz P γ + 14) / betaLog P γ

/-- `v'` (KC (3.10), least admissible). -/
def vFz (P : DisorderLaw) (γ : ℝ) : ℝ := (κFz P * ellFz P γ + 28) / betaLog P γ

/-- `K` (KC (3.10), least admissible). -/
def KFz (P : DisorderLaw) (γ : ℝ) : ℝ := (κFz P * ellFz P γ + 14) / betaLog P γ

/-- `δ₀` (KC (3.10), least admissible at `ρ = 1/12`). -/
def δFz (P : DisorderLaw) (γ : ℝ) : ℝ := 2 * Real.log 12 / betaLog P γ

theorem coef_le {β X : ℝ} (hβ : 0 < β) : X ≤ β * (X / β) := by rw [mul_div_cancel₀ _ hβ.ne']

theorem κFz_val (P : DisorderLaw) : κFz P = 1 / 400000 := κB_T3_val P QUConst.qStar 0

section Range
variable (P : DisorderLaw) {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
include hγ

/-- `b̃ = ε^{1+κ_B}` at the frozen run constants. -/
theorem bt_fz : (QUFin.Cs hγ).bt = ((F3 P QUConst.qStar).P γ).ε ^ (1 + κFz P) := QUFin.bs_eq hγ

theorem ell_gt : 64000000 < ellFz P γ := by
  have hε := QXFinal.eps_X hγ
  have hlt := QPNumChk.C1_eps_lt P QUConst.qStar (QUConst.condQ_qStar P).S_pos hγ
  have h1 := Real.log_lt_log hε.1 hlt
  rw [Real.log_exp] at h1
  unfold ellFz
  rw [one_div, Real.log_inv]
  linarith

/-- `β = (1 + κ_B) ℓ / 2`. -/
theorem betaLog_eq : betaLog P γ = (1 + κFz P) * ellFz P γ / 2 := by
  have hε := QXFinal.eps_X hγ
  unfold betaLog ellFz
  rw [QUFin.bs_eq hγ, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_rpow hε.1]
  unfold κFz
  ring

theorem betaLog_pos : 0 < betaLog P γ := by
  rw [betaLog_eq P hγ, κFz_val P]
  have := ell_gt P hγ
  linarith

/-- **The four distance constants are in `(0, 1]`** (in fact about `10⁻⁵`, `5·10⁻⁶`, `5·10⁻⁶`, `1.6·10⁻⁷`). -/
theorem consts_le_one :
    (0 < uFz P γ ∧ uFz P γ ≤ 1) ∧ (0 < vFz P γ ∧ vFz P γ ≤ 1) ∧ (0 < KFz P γ ∧ KFz P γ ≤ 1) ∧
      (0 < δFz P γ ∧ δFz P γ ≤ 1) := by
  have hβ := betaLog_pos P hγ
  have hβe := betaLog_eq P hγ
  have hκ := κFz_val P
  have hℓ := ell_gt P hγ
  rw [hκ] at hβe
  have hl12 : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have hl12' : Real.log 12 ≤ 11 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12)
    linarith
  unfold uFz vFz KFz δFz
  rw [hκ]
  refine ⟨⟨div_pos (by linarith) hβ, (div_le_one hβ).2 (by linarith)⟩,
    ⟨div_pos (by linarith) hβ, (div_le_one hβ).2 (by linarith)⟩,
    ⟨div_pos (by linarith) hβ, (div_le_one hβ).2 (by linarith)⟩,
    ⟨div_pos (by linarith) hβ, (div_le_one hβ).2 (by linarith)⟩⟩

/-! ## 2. `YThrF3C` and KC's numerics at the frozen geometry and constants -/

/-- **Every field of `YThrF3C` at the frozen geometry and constants**, `c₀ = 9/10` (so `4/5 < c₀ ≤ cg = 1`). -/
theorem yThrF3C_fz :
    YThrF3C P γ (geo (F3 P QUConst.qStar) γ) (QUFin.Cs hγ) 2 (QUFin.βBs P) (9 / 10)
      (uFz P γ) (vFz P γ) (KFz P γ) (δFz P γ) := by
  have hR := QUFin.runConst_s hγ
  have hβ : 0 < Real.log (1 / (QUFin.Cs hγ).bt) / (QUFin.Cs hγ).Cbox := betaLog_pos P hγ
  obtain ⟨⟨hu, -⟩, ⟨hv, -⟩, ⟨hK, -⟩, ⟨hδ, -⟩⟩ := consts_le_one P hγ
  have hdel : (1 : ℝ) / 40000 ≤ QUFin.βBs P * min 1 (2 / (QUFin.Cs hγ).Cbox) / 2 -
      (kOf (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ).κB := by
    have e : QUFin.βBs P * min 1 (2 / (QUFin.Cs hγ).Cbox) / 2 -
        (kOf (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ).κB = QUConst.qStar.δ := hR.2.2.2.2.1
    rw [e]; show (1 : ℝ) / 40000 ≤ 1; norm_num
  have htag : ∀ k : ℕ, 1 ≤ ((F3 P QUConst.qStar).P γ).a (k + 1) := fun k => by
    show 1 ≤ QPConstEx.aT (k + 1)
    have := QPConstEx.aT_ge k
    omega
  exact
    { bt_pos := hR.1, bt_six := hR.2.1, bt_eps := hR.2.2.1, dstar_nonneg := hR.2.2.2.1
      delta := hdel
      small_c0 := QPNumChk.C2_small_c0 P hγ hdel
      cg_ge := by show (9 / 10 : ℝ) ≤ 1; norm_num
      tag_one := htag
      u_nonneg := hu.le, v_nonneg := hv.le, K_nonneg := hK.le, δ0_pos := hδ
      up_u := coef_le hβ, up_v := coef_le hβ, up_K := coef_le hβ, up_δ := coef_le hβ }

omit hγ in
/-- The threshold `c₀ = 9/10` is inside `(4/5, cg]` with `cg = 1`. -/
theorem c0_window : (4 / 5 : ℝ) < 9 / 10 ∧ (9 / 10 : ℝ) ≤ (geo (F3 P QUConst.qStar) γ).cg ∧
    (geo (F3 P QUConst.qStar) γ).cg ≤ 1 := by
  refine ⟨by norm_num, ?_, le_rfl⟩
  show (9 / 10 : ℝ) ≤ 1
  norm_num

/-- **KC's numeric record at the frozen constants**: `B = 4`, `ρ = 1/12`, `c₁ = 14`, and `u, v', K, δ₀` as
frozen (`KCNum` at `cg = 1`; all of KC (3.7)–(3.10), DR (10.3) are fields of the record). -/
theorem kcNum_fz :
    ∃ N : KCNum (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (QUFin.Cs hγ) 2 1,
      N.B = 4 ∧ N.ρ = 1 / 12 ∧ N.c1 = 14 ∧ N.u = uFz P γ ∧ N.v' = vFz P γ ∧ N.K = KFz P γ ∧
        N.δ0 = δFz P γ := by
  have hT := yThrF3C_fz P hγ
  exact ⟨kcNum_T3C hγ (cg := 1) (uFz P γ) (vFz P γ) (KFz P γ) (δFz P γ) hT.bt_pos
    (drConsts_T3 P hγ hT.bt_pos hT.bt_six hT.bt_eps hT.dstar_nonneg hT.delta) hT.small_c0 hT.cg_ge
    hT.tag_one hT.u_nonneg hT.v_nonneg hT.K_nonneg hT.δ0_pos hT.up_u hT.up_v hT.up_K hT.up_δ,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. The ledger conditions (closures per kind) -/

/-- The ledger at the frozen exponents: `us = 160`, `r = 1 + κ_B` (`b̃ = ε^r`); `lam`, `A`, `D̄` free. -/
def ledFz (P : DisorderLaw) (γ lam A Dbar : ℝ) : Ledg :=
  ⟨((F3 P QUConst.qStar).P γ).ε, 160, lam, A, Dbar, 1 + κFz P⟩

/-- **The ledger closes at the frozen constants** for every `lam ≤ 1`, `A, D̄ ≥ 0` with `D̄ A ε ≤ 1/4` (C4a).
Hence (`frozenRowsJG_of_D`) every kind closes: own free `3/10 + 1/10 ≤ rate`, own core
`2b̃^{τm} + b̃^{τm}`, up `2b̃^{d/C_♯} + b̃^{d/C_♯}`, low `29/10 + 1/10`. -/
theorem ledgOK_fz {lam A Dbar : ℝ} (hlam : lam ≤ 1) (hA : 0 ≤ A) (hDb : 0 ≤ Dbar)
    (hc : Dbar * A * ((F3 P QUConst.qStar).P γ).ε ≤ 1 / 4) :
    LedgOK (ledFz P γ lam A Dbar) (QUFin.Cs hγ) := by
  have hε := QXFinal.eps_X hγ
  have hε' := QPNumChk.C1_eps_lt_eDR P hγ
  have hκ := κFz_val P
  have hpow : ∀ x : ℝ, 1 ≤ x → ((F3 P QUConst.qStar).P γ).ε ^ x ≤ ((F3 P QUConst.qStar).P γ).ε := by
    intro x hx
    have h := Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 hx
    rwa [Real.rpow_one] at h
  refine
    { eps_pos := hε.1
      eps_lt := by show ((F3 P QUConst.qStar).P γ).ε < 1; linarith
      A_nonneg := hA
      D_nonneg := hDb
      r_nonneg := by show 0 ≤ 1 + κFz P; rw [hκ]; norm_num
      r_le := by show 1 + κFz P ≤ 160; rw [hκ]; norm_num
      lam_lt := by show lam < 160 - (1 + κFz P); rw [hκ]; linarith
      const := ?_
      bt_eq := bt_fz P hγ
      small := ?_ }
  · show Dbar * A * ((F3 P QUConst.qStar).P γ).ε ^ ((160 : ℝ) - (1 + κFz P)) ≤
      1 - ((F3 P QUConst.qStar).P γ).ε ^ ((160 : ℝ) - (1 + κFz P) - lam)
    have h1 := hpow ((160 : ℝ) - (1 + κFz P)) (by rw [hκ]; norm_num)
    have h2 := hpow ((160 : ℝ) - (1 + κFz P) - lam) (by rw [hκ]; linarith)
    have h3 : Dbar * A * ((F3 P QUConst.qStar).P γ).ε ^ ((160 : ℝ) - (1 + κFz P)) ≤
        Dbar * A * ((F3 P QUConst.qStar).P γ).ε :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hDb hA)
    linarith
  · show ((F3 P QUConst.qStar).P γ).ε ^ (1 + κFz P) ≤ 1 / 10
    have h1 := hpow (1 + κFz P) (by rw [hκ]; norm_num)
    linarith

/-- **At Dan's ledger values** (`D̄ = 3/2`, `A = 96·1813(1 + C_res)/τ₀`, `lam = κ_B + 108/10⁶`;
`QU_PLAN_INV.md` §8, from his logs, not Lean), CONDITIONAL on `CresT ≤ exp(6·10⁷)` (C4a,
`QPNumChk.C4_DAe`; the tree has no numeric bound on `CresT`). -/
theorem ledgOK_dan (hC : QPConstEx.CresT ≤ Real.exp 60000000) :
    LedgOK (ledFz P γ (κFz P + 108 / 10 ^ 6)
      (96 * (1813 * (1 + QPConstEx.CresT)) / QPConstEx.τT P.densityBound) (3 / 2)) (QUFin.Cs hγ) := by
  have hCr : 0 ≤ QPConstEx.CresT := by linarith [QPConstEx.CresT_ge_two]
  refine ledgOK_fz P hγ (by rw [κFz_val P]; norm_num)
    (div_nonneg (by positivity) (QPConstEx.τT_pos _).le) (by norm_num) (QPNumChk.C4_DAe P hγ hC)

/-! ## 4. The frozen bundle -/

/-- **The open SEL-CERT inputs at the frozen geometry and constants** (FROZEN). Only the Y class `cls` and the
leading-part provider `Λp` are existential; the ledger constants `Ld` are a parameter (to be fixed with S2).
Fields: `YSlotsR` and `YInertR` at `geo` (M7–M10), FREE-COEF, homogeneity on `D_c^{gap}`, the gap-factor-2
link (M11), and the lines bundle in decay form on `D_c^{gap}` (S1–S5, M12). -/
def SelInputsFz (Ld : Ledg) : Prop :=
  ∃ (cls : YClassR (F3 P QUConst.qStar) γ) (Λp : LeadProv),
    YSlotsR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) (T3 P QUConst.qStar)
      (geo (F3 P QUConst.qStar) γ) (selY (F3 P QUConst.qStar) γ QPBXY.kT cls)
      (uFz P γ) (vFz P γ) (KFz P γ) (δFz P γ) ∧
    YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (geo (F3 P QUConst.qStar) γ) ∧
    AllRec (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) (FreeCoefR Λp) ∧
    AllRec (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (QPGateC.HomRG (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (geo (F3 P QUConst.qStar) γ)
        (QUFin.Cs hγ) 2 Λp) ∧
    AllRec (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (fun L e _ c => LamGap2 (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ Λp L e c) ∧
    AllRec (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (FrozenRowsJD (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (geo (F3 P QUConst.qStar) γ) Λp
        (QUFin.Cs hγ) 2 Ld)

/-- **The frozen bundle gives route (C)'s restated inputs** (`SelInputsCG`), under the ledger conditions. -/
theorem selInputsCG_of_fz {Ld : Ledg} (hL : LedgOK Ld (QUFin.Cs hγ)) (h : SelInputsFz P hγ Ld) :
    SelInputsCG P γ := by
  obtain ⟨cls, Λp, hS, hI, hF, hH, hG, hR⟩ := h
  exact ⟨geo (F3 P QUConst.qStar) γ, QUFin.Cs hγ, 2, QUFin.βBs P, 9 / 10, uFz P γ, vFz P γ, KFz P γ,
    δFz P γ, cls, Λp, le_rfl, yThrF3C_fz P hγ, hS, hI, hF, hH, hG,
    fun L ω j i t hf pv τ hτ hne keep => frozenRowsJG_of_D hL (hR L ω j i t hf pv τ hτ hne keep)⟩

/-- **SEL-CERT on `D_c^{gap}` from the frozen bundle.** -/
theorem selCertG_fz {Ld : Ledg} (hL : LedgOK Ld (QUFin.Cs hγ)) (h : SelInputsFz P hγ Ld) :
    QPGateC.SelCertGStmt (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (T3 P QUConst.qStar) QPBXY.kT :=
  selCertG_routeCG P hγ (selInputsCG_of_fz P hγ hL h)

end Range

end QPGeoFz

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPGeoFz
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open QXFinal3

def κFzg (P : DisorderLaw) : ℝ := (F3g Crec P QUConst.qStar).bp.κB

def ellFzg (P : DisorderLaw) (γ : ℝ) : ℝ := Real.log (1 / ((F3g Crec P QUConst.qStar).P γ).ε)

def betaLogg (P : DisorderLaw) (γ : ℝ) : ℝ := Real.log (1 / (QUFin.bsg Crec) P γ) / 2

def uFzg (P : DisorderLaw) (γ : ℝ) : ℝ := (2 * (κFzg Crec) P * (ellFzg Crec) P γ + 14) / (betaLogg Crec) P γ

def vFzg (P : DisorderLaw) (γ : ℝ) : ℝ := (κFzg Crec P * (ellFzg Crec) P γ + 28) / (betaLogg Crec) P γ

def KFzg (P : DisorderLaw) (γ : ℝ) : ℝ := (κFzg Crec P * (ellFzg Crec) P γ + 14) / (betaLogg Crec) P γ

def δFzg (P : DisorderLaw) (γ : ℝ) : ℝ := 2 * Real.log 12 / (betaLogg Crec) P γ

end QPGeoFz
namespace QPGeoFz
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QPBXTCCertYH QXFinal3

theorem κFz_valg (P : DisorderLaw) : (κFzg Crec) P = 1 / 400000 := (κB_T3_valg (Crec := Crec)) P QUConst.qStar 0

end QPGeoFz
namespace QPGeoFz
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QPT2Cat QPBXTCCertYH QXFinal3
variable (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
include hγ

theorem bt_fzg : (QUFin.Csg Crec hγ).bt = ((F3g Crec P QUConst.qStar).P γ).ε ^ (1 + (κFzg Crec) P) := QUFin.bs_eqg hγ

theorem ell_gtg : 64000000 < (ellFzg Crec) P γ := by
  have hε := QXFinal.eps_X hγ
  have hlt := QPNumChk.C1_eps_ltg P QUConst.qStar (QUConst.condQ_qStarg (Crec := Crec) P).S_pos hγ
  have h1 := Real.log_lt_log hε.1 hlt
  rw [Real.log_exp] at h1
  unfold ellFzg
  rw [one_div, Real.log_inv]
  linarith

theorem betaLog_eqg : (betaLogg Crec) P γ = (1 + (κFzg Crec) P) * (ellFzg Crec) P γ / 2 := by
  have hε := QXFinal.eps_X hγ
  unfold betaLogg ellFzg
  rw [QUFin.bs_eqg hγ, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_rpow hε.1]
  unfold κFzg
  ring

theorem betaLog_posg : 0 < (betaLogg Crec) P γ := by
  rw [(betaLog_eqg (Crec := Crec)) P hγ, (κFz_valg (Crec := Crec)) P]
  have := (ell_gtg (Crec := Crec)) P hγ
  linarith

theorem consts_le_oneg :
    (0 < (uFzg Crec) P γ ∧ (uFzg Crec) P γ ≤ 1) ∧ (0 < (vFzg Crec) P γ ∧ (vFzg Crec) P γ ≤ 1) ∧ (0 < (KFzg Crec) P γ ∧ (KFzg Crec) P γ ≤ 1) ∧
      (0 < (δFzg Crec) P γ ∧ (δFzg Crec) P γ ≤ 1) := by
  have hβ := (betaLog_posg (Crec := Crec)) P hγ
  have hβe := (betaLog_eqg (Crec := Crec)) P hγ
  have hκ := (κFz_valg (Crec := Crec)) P
  have hℓ := (ell_gtg (Crec := Crec)) P hγ
  rw [hκ] at hβe
  have hl12 : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have hl12' : Real.log 12 ≤ 11 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12)
    linarith
  unfold uFzg vFzg KFzg δFzg
  rw [hκ]
  refine ⟨⟨div_pos (by linarith) hβ, (div_le_one hβ).2 (by linarith)⟩,
    ⟨div_pos (by linarith) hβ, (div_le_one hβ).2 (by linarith)⟩,
    ⟨div_pos (by linarith) hβ, (div_le_one hβ).2 (by linarith)⟩,
    ⟨div_pos (by linarith) hβ, (div_le_one hβ).2 (by linarith)⟩⟩

theorem yThrF3C_fzg :
    (YThrF3Cg Crec) P γ (geo (F3g Crec P QUConst.qStar) γ) (QUFin.Csg Crec hγ) 2 (QUFin.βBsg Crec P) (9 / 10)
      (uFzg Crec P γ) (vFzg Crec P γ) (KFzg Crec P γ) (δFzg Crec P γ) := by
  have hR := QUFin.runConst_sg hγ
  have hβ : 0 < Real.log (1 / (QUFin.Csg Crec hγ).bt) / (QUFin.Csg Crec hγ).Cbox := (betaLog_posg (Crec := Crec)) P hγ
  obtain ⟨⟨hu, -⟩, ⟨hv, -⟩, ⟨hK, -⟩, ⟨hδ, -⟩⟩ := (consts_le_oneg (Crec := Crec)) P hγ
  have hdel : (1 : ℝ) / 40000 ≤ (QUFin.βBsg Crec) P * min 1 (2 / (QUFin.Csg Crec hγ).Cbox) / 2 -
      (kOf (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ).κB := by
    have e : (QUFin.βBsg Crec) P * min 1 (2 / (QUFin.Csg Crec hγ).Cbox) / 2 -
        (kOf (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ).κB = QUConst.qStar.δ := hR.2.2.2.2.1
    rw [e]; show (1 : ℝ) / 40000 ≤ 1; norm_num
  have htag : ∀ k : ℕ, 1 ≤ ((F3g Crec P QUConst.qStar).P γ).a (k + 1) := fun k => by
    show 1 ≤ QPConstEx.aT (k + 1)
    have := QPConstEx.aT_ge k
    omega
  exact
    { bt_pos := hR.1, bt_six := hR.2.1, bt_eps := hR.2.2.1, dstar_nonneg := hR.2.2.2.1
      delta := hdel
      small_c0 := QPNumChk.C2_small_c0g P hγ hdel
      cg_ge := by show (9 / 10 : ℝ) ≤ 1; norm_num
      tag_one := htag
      u_nonneg := hu.le, v_nonneg := hv.le, K_nonneg := hK.le, δ0_pos := hδ
      up_u := coef_le hβ, up_v := coef_le hβ, up_K := coef_le hβ, up_δ := coef_le hβ }

end QPGeoFz
namespace QPGeoFz
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open QXFinal3
variable (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
include hγ

def ledFzg (P : DisorderLaw) (γ lam A Dbar : ℝ) : Ledg :=
  ⟨((F3g Crec P QUConst.qStar).P γ).ε, 160, lam, A, Dbar, 1 + (κFzg Crec) P⟩

end QPGeoFz
