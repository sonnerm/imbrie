import imbrie.I1FInst
import imbrie.QPConstExPre
import imbrie.QPT2CatDef
import imbrie.I1GateDer

/-! # QPConstExT2 · package QC4: the Type II constants at CONST's family

Round QA, package **QC4** (`QD_workorder.md`, CONST rung "step 10 for the probabilistic half"),
log `QP_QC4_log.md`.

* **`K2 ρ_0`**: T2B's `Consts` at T\* (`i1z_constants_full.md` §§2.3–2.5, CP2-P §6,
  `numerics/i1z_cfull_eval.txt` T\* column). Every value is either the exact T\* formula or a
  rational *upper* bound of it, and every field is one-sided in the direction "larger is
  admissible" (a budget, a threshold prefactor, an envelope exponent), except `g_0`, `η_J` (exact):
  `V = 1 + 3q₋/(β′a_0(q₋ − 1)) = 317/266` (exact), `C_κ = 3C_seed + 3 = 434937`,
  `C_Σ = G_HC_G = 45741.18… ≤ 45742`, `C_R = 3K_Q + 1 = 180745` (T2B's pivot dimension, = EC's
  `C_Q`), `g_0 = 1 − η_0 = 4/5`, `η_J = s_ξ/(1−η_0) = 3/4`, `G_H = 4D = 77760`,
  `ρ = (4 + 2/θ)q_0 + 2C_G/(3a_0) = 0.359804… ≤ 9/25`, `C_E = 34262.74… ≤ 34263`,
  `C = 10^6 ≥ max(C_old, C_cover)` (CP2-T (8.2a); `C_old = 1.0106·10^5`, `C_cover ≈ 3.6·10^5`),
  and the rule's `κ = 5·10^{−6}`, `κ_B = κ/2`, `τ_0 = τT ρ_0` (so `kOf` is `K2 ρ_0`, `kOf_T2of`).
* **`EHT`**: CP2-P (3.3) at T\*, as an expression (`C_pack = PP.Cp (13/10)`, `A = 10^{16}`);
  everything below is stated for any `Eenc ≥ 0` (`T2of`).
* **`fpT`**: the filter parameters of `I1FInst.par0` with the smooth gate `I1GateDer.cutoff`
  (`= 1` on `(−∞, 1/4]`, `= 0` on `[1/2, ∞)`). `T2of ρ_0 fp Eenc` uses `ϑ := fp.ϑ`, so the gate
  of the Type II formal run is the gate of `fp` (`T2of_ϑ_one`): pass T1's `par'` to link them.
* rows: `ηT2_pos` (`η > 0`), the band cut `eIIof`/`eIIofg` with `rII_band_of`/`rII_band_FX`
  (`r_II ≤ e^{−λ}/12`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal

namespace QPConstEx

/-! ## The constants of T2B at T\* -/

/-- `V = 1 + 3q₋/(β′a_0(q₋ − 1)) = 1 + 5.1/26.6 = 317/266` (exact). -/
def VT2 : ℝ := 317 / 266

/-- `C_κ = 3C_seed + 3` (`C_seed = 144978`; three channels per site, plus exterior bonds). -/
def CκT2 : ℝ := 3 * 144978 + 3

/-- `C_Σ = G_HC_G = 77760 · C_G`, `C_G = 1/q_- + O(10^{−13})`: `45741.18… ≤ 45742`. -/
def CsigT2 : ℝ := 45742

/-- T2B's pivot dimension per radial tag `C_R = 3K_Q + 1` (`K_Q = 60248`; EC's `C_Q`). -/
def CRT2 : ℝ := 3 * 60248 + 1

/-- `g_0 = 1 − η_0 = 4/5`. -/
def g0T2 : ℝ := 4 / 5

/-- `η_J = s_ξ/(1 − η_0) = (3/5)/(4/5) = 3/4`. -/
def ηJT2 : ℝ := 3 / 4

/-- `G_H = 4D = 4⌈4P⌉ = 77760` (`P = 2P_0(⌈log₂72C_θ⌉ + 1) = 4860`). -/
def GHT2 : ℕ := 77760

/-- `ρ = (4 + 2/θ)q_0 + 2C_G/(3a_0) = 7/20 + C_G/60 = 0.359804… ≤ 9/25`. -/
def ρT2 : ℝ := 9 / 25

/-- `C_E = 34262.74… ≤ 34263` (EC l.174 at T\*). -/
def CET2 : ℝ := 34263

/-- The threshold prefactor `C = 10^6 ≥ max(C_old, C_cover)` (CP2-T (8.2a)). -/
def CT2 : ℝ := 10 ^ 6

end QPConstEx

/-! ## QRPC: the constant record `(B_sh, C_E)` (log `QR_PC_log.md`)

The two constants that move between the original T\* values and Route CE (`QR_B2_log.md`):
Y's short-endpoint term `B_sh` (`QPBXY.kT.Bsh`) and the content constant `C_E` (BX's `cBX.CE` and
T2B's `K2.CE`, hence `η`, the band cut `eIIof`, the cut `εX3` and the family `F3`).  Every definition
of the top theorem's cone that hard-codes them has a generic sibling with suffix `g` taking a
`ConstRec`; the old names are definitionally the `ConstRec.old` instances.  `Adm C` bundles the
numeric facts the generic proofs use. -/

namespace QRPC
open QPConstEx

/-- **The constant record**: `B_sh` (Y's short-endpoint term) and `C_E` (BX's and T2B's). -/
structure ConstRec where
  Bsh : ℝ
  CE : ℝ

/-- The original T\* values: `B_sh = 1246.2`, `C_E = 34263`. -/
def ConstRec.old : ConstRec := ⟨12462 / 10, 34263⟩

/-- Route CE (`QR_B2_log.md`): `B_sh = 5282`, `C_E = 38299`. -/
def ConstRec.new : ConstRec := ⟨5282, 38299⟩

/-- `C_E(k, V)` of Y (`QUY2Erase.CE`) at `k = {kT with Bsh := B}`, `V = 317/266`, without the `B` term. -/
def CEyBase : ℝ :=
  3 + 317 / 266 * 144 + 16 * 270 * (78 / 19) * (1 / 20) + 8 * 270 * (39 / 10) * (10 / 17 + 1 / 10 ^ 12) +
    32 * 270 * 3 + 4 * 270

/-- **The numeric facts the generic proofs use** (each one discharged at `old` and at `new`). -/
class Adm (C : ConstRec) : Prop where
  /-- the bracket of `η` (`bracket_pos`) -/
  bracket_pos : 0 < 1 - ρT2 - κT * C.CE - κBT * CsigT2
  /-- `hCE`: `C_E(k_T, V) ≤ C_E` (`QPBXY.CE_kT_le`) -/
  CE_kT_le : CEyBase + C.Bsh ≤ C.CE
  /-- `0 ≤ C_E` (the `by show 0 ≤ CET2; norm_num` lines) -/
  CE_nonneg : 0 ≤ C.CE
  /-- `0 ≤ B_sh` (Y's budget constants are nonnegative) -/
  Bsh_nonneg : 0 ≤ C.Bsh

instance adm_old : Adm ConstRec.old where
  bracket_pos := by norm_num [ConstRec.old, ρT2, κT, κBT, CsigT2]
  CE_kT_le := by norm_num [ConstRec.old, CEyBase]
  CE_nonneg := by norm_num [ConstRec.old]
  Bsh_nonneg := by norm_num [ConstRec.old]

instance adm_new : Adm ConstRec.new where
  bracket_pos := by norm_num [ConstRec.new, ρT2, κT, κBT, CsigT2]
  CE_kT_le := by norm_num [ConstRec.new, CEyBase]
  CE_nonneg := by norm_num [ConstRec.new]
  Bsh_nonneg := by norm_num [ConstRec.new]

end QRPC

namespace QPConstEx
open ImbrieModel ImbrieModel.QPT2Moment QRPC

/-- **T2B's constants at T\*** for the density bound `ρ_0` (`κ`, `κ_B`, `τ_0` the rule's). -/
def K2 (ρ0 : ℝ≥0) : Consts where
  V := VT2
  Cκ := CκT2
  Csig := CsigT2
  CR := CRT2
  g0 := g0T2
  ηJ := ηJT2
  GH := GHT2
  ρ := ρT2
  κ := κT
  CE := CET2
  κB := κBT
  C := CT2
  τ0 := τT ρ0

/-- `K2` at a constant record (`C_E := C.CE`); `K2 = K2g ConstRec.old` definitionally. -/
def K2g (C : ConstRec) (ρ0 : ℝ≥0) : Consts := { K2 ρ0 with CE := C.CE }

example (ρ0 : ℝ≥0) : K2g ConstRec.old ρ0 = K2 ρ0 := rfl

theorem K2g_legal (C : ConstRec) (ρ0 : ℝ≥0) : (K2g C ρ0).Legal where
  GH_pos := by simp [K2g, K2, GHT2]
  V_nonneg := by simp only [K2g, K2, VT2]; norm_num
  Cκ_nonneg := by simp only [K2g, K2, CκT2]; norm_num
  κB_nonneg := κBT_pos.le
  g0_pos := by simp only [K2g, K2, g0T2]; norm_num
  ηJ_lt := by simp only [K2g, K2, ηJT2]; norm_num
  τ0_pos := τT_pos ρ0
  τ0_le := (τT_le ρ0).trans (by norm_num)

theorem K2_legal (ρ0 : ℝ≥0) : (K2 ρ0).Legal := K2g_legal ConstRec.old ρ0

/-! ## `η > 0` -/

/-- The bracket of `η`: `1 − ρ − κC_E − κ_BC_Σ = 0.354330 > 0`. -/
theorem bracket_pos : 0 < 1 - ρT2 - κT * CET2 - κBT * CsigT2 := by
  norm_num [κT, κBT, CET2, CsigT2, ρT2]

/-- `η = (1 − ρ − κC_E − κ_BC_Σ)/(2G_H)`. -/
def ηT2 : ℝ := (1 - ρT2 - κT * CET2 - κBT * CsigT2) / (2 * 77760)

/-- `η` at a constant record. -/
def ηT2g (C : ConstRec) : ℝ := (1 - ρT2 - κT * C.CE - κBT * CsigT2) / (2 * 77760)

example : ηT2g ConstRec.old = ηT2 := rfl

theorem K2g_η (C : ConstRec) (ρ0 : ℝ≥0) : (K2g C ρ0).η = ηT2g C := by
  simp only [Consts.η, Consts.s, K2g, K2, GHT2, ηT2g]
  push_cast
  ring

theorem K2_η (ρ0 : ℝ≥0) : (K2 ρ0).η = ηT2 := K2g_η ConstRec.old ρ0

theorem ηT2g_pos {C : ConstRec} [Adm C] : 0 < ηT2g C := by
  unfold ηT2g; have := Adm.bracket_pos (C := C); positivity

theorem ηT2_pos : 0 < ηT2 := by
  unfold ηT2; have := bracket_pos; positivity

/-! ## `E_H` (CP2-P (3.3)) -/

/-- `H_0 = C_seed + 2G`. -/
def H0T : ℝ := 144978 + 2 * 216

/-- `ϑ_H = q_-^{−1} + GC_pack/A`. -/
def ϑHT : ℝ := 10 / 17 + 216 * PP.Cp (13 / 10) / 10 ^ 16

/-- `T = (q_-^{−1} + C_packH_0/A)/(1 − ϑ_H)` (CP2-P (3.1)). -/
def THT : ℝ := (10 / 17 + PP.Cp (13 / 10) * H0T / 10 ^ 16) / (1 - ϑHT)

/-- **`E_H = (C_seed + H_0 + 1) log 2 + [12G + (G + 8) log 2] T`** (CP2-P (3.3)), `≈ 2.052·10^5`. -/
def EHT : ℝ := (144978 + H0T + 1) * Real.log 2 + (12 * 216 + (216 + 8) * Real.log 2) * THT

theorem Cp_pos : 0 < PP.Cp (13 / 10) := by
  unfold PP.Cp
  have h : (2 : ℝ) ^ (1 - (13 : ℝ) / 10) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have : 0 < 2 / (1 - (2 : ℝ) ^ (1 - (13 : ℝ) / 10)) := div_pos (by norm_num) (by linarith)
  linarith

theorem ϑHT_lt : ϑHT < 1 := by
  unfold ϑHT
  have := Cp_le
  have : 216 * PP.Cp (13 / 10) / 10 ^ 16 ≤ 216 * 16 / 10 ^ 16 := by gcongr
  have : (216 * 16 : ℝ) / 10 ^ 16 < 7 / 17 := by norm_num
  linarith

theorem THT_nonneg : 0 ≤ THT := by
  unfold THT H0T
  have := Cp_pos
  have := ϑHT_lt
  apply div_nonneg (by positivity) (by linarith)

theorem EHT_nonneg : 0 ≤ EHT := by
  unfold EHT H0T
  have := THT_nonneg
  have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  positivity

/-! ## The filter parameters and the gate -/

/-- **The filter parameters**: `I1FInst.par0` with the smooth gate `I1GateDer.cutoff`. -/
def fpT : I1FRun.Params :=
  { I1FInst.par0 with
    ϑ := I1GateDer.cutoff
    ϑ_zero := fun _ hs => I1GateDer.cutoff_eq_zero hs
    ϑ_one := fun _ hs => I1GateDer.cutoff_eq_one hs }

/-- **The Type II parameters** with filter parameters `fp` (the gate is `fp.ϑ`) and `E_enc`. -/
def T2of (ρ0 : ℝ≥0) (fp : I1FRun.Params) (Eenc : ℝ) : QPT2Cat.T2Par :=
  ⟨fp, fp.ϑ, K2 ρ0, EHT, Eenc⟩

/-- `T2of` at a constant record (T2B's constants `K2g C`). -/
def T2ofg (C : ConstRec) (ρ0 : ℝ≥0) (fp : I1FRun.Params) (Eenc : ℝ) : QPT2Cat.T2Par :=
  ⟨fp, fp.ϑ, K2g C ρ0, EHT, Eenc⟩

example (ρ0 : ℝ≥0) (fp : I1FRun.Params) (Eenc : ℝ) : T2ofg ConstRec.old ρ0 fp Eenc = T2of ρ0 fp Eenc := rfl

theorem T2ofg_ϑ_one (C : ConstRec) (ρ0 : ℝ≥0) (fp : I1FRun.Params) (Eenc : ℝ) :
    ∀ s, s ≤ 1 / 4 → (T2ofg C ρ0 fp Eenc).ϑ s = 1 := fp.ϑ_one

/-- **`ϑ = 1` on `(−∞, 1/4]`** (as `FC.wRunC_rule` asks). -/
theorem T2of_ϑ_one (ρ0 : ℝ≥0) (fp : I1FRun.Params) (Eenc : ℝ) :
    ∀ s, s ≤ 1 / 4 → (T2of ρ0 fp Eenc).ϑ s = 1 := fp.ϑ_one

/-! ## Item 2: `Legal`, `E_cat ≥ 0`, `0 < ε ≤ 1` -/

/-- `kOf` at a cut of CONST's family is `K2 ρ_0` (the rule's `κ = κT`, `τ_0 = τT ρ_0`). -/
theorem kOf_T2of (ρ0 : ℝ≥0) (fp : I1FRun.Params) (Eenc εx γ : ℝ) :
    QPT2Cat.kOf (T2of ρ0 fp Eenc) (FTc ρ0 εx) γ = K2 ρ0 := rfl

/-- **`(kOf T F γ).Legal`** for every `γ` (not only in range). -/
theorem kLegal_T2of (ρ0 : ℝ≥0) (fp : I1FRun.Params) (Eenc εx γ : ℝ) :
    (QPT2Cat.kOf (T2of ρ0 fp Eenc) (FTc ρ0 εx) γ).Legal := by
  rw [kOf_T2of]; exact K2_legal ρ0

theorem kOf_T2ofg (C : ConstRec) (ρ0 : ℝ≥0) (fp : I1FRun.Params) (Eenc εx γ : ℝ) :
    QPT2Cat.kOf (T2ofg C ρ0 fp Eenc) (FTc ρ0 εx) γ = K2g C ρ0 := rfl

theorem kLegal_T2ofg (C : ConstRec) (ρ0 : ℝ≥0) (fp : I1FRun.Params) (Eenc εx γ : ℝ) :
    (QPT2Cat.kOf (T2ofg C ρ0 fp Eenc) (FTc ρ0 εx) γ).Legal := by
  rw [kOf_T2ofg]; exact K2g_legal C ρ0

theorem Ecat_T2of (ρ0 : ℝ≥0) (fp : I1FRun.Params) {Eenc : ℝ} (hE : 0 ≤ Eenc) :
    0 ≤ QPT2Cat.Ecat (T2of ρ0 fp Eenc) := by
  unfold QPT2Cat.Ecat T2of; have := EHT_nonneg; dsimp only; linarith

theorem Ecat_T2ofg (C : ConstRec) (ρ0 : ℝ≥0) (fp : I1FRun.Params) {Eenc : ℝ} (hE : 0 ≤ Eenc) :
    0 ≤ QPT2Cat.Ecat (T2ofg C ρ0 fp Eenc) := Ecat_T2of ρ0 fp hE

/-- `0 < ε ≤ 1` on the range of every cut of CONST's family. -/
theorem eps_c {ρ0 : ℝ≥0} {εx γ : ℝ} (hγ : (FTc ρ0 εx).InRange γ) :
    0 < ((FTc ρ0 εx).P γ).ε ∧ ((FTc ρ0 εx).P γ).ε ≤ 1 := by
  obtain ⟨h0, h1⟩ := eps_of_inRange (inRange_of_c hγ)
  exact ⟨h0, h1.le.trans ((εb_le_half ρ0).trans (by norm_num))⟩

/-! ## Item 3: the Type II band -/

/-- `E_*` with the density bound replaced by `ρ_0` (an upper bound of `(K2 ρ_0).Estar P`). -/
def EstarB (ρ0 : ℝ≥0) : ℝ :=
  (K2 ρ0).Cκ * Real.log (max 1 (2 * (ρ0 : ℝ))) +
    (K2 ρ0).s * ((K2 ρ0).C + (K2 ρ0).V * (-Real.log (K2 ρ0).τ0) + (K2 ρ0).V * Real.log (K2 ρ0).Km +
      (K2 ρ0).Csig) +
    (K2 ρ0).V * Real.log (2 + 6 * (K2 ρ0).KJ)

theorem Estar_le (ρ0 : ℝ≥0) (P : DisorderLaw) (hρ : P.densityBound ≤ ρ0) :
    (K2 ρ0).Estar P ≤ EstarB ρ0 := by
  unfold Consts.Estar EstarB
  have hρ' : (P.densityBound : ℝ) ≤ ρ0 := by exact_mod_cast hρ
  have hlog : Real.log (max 1 (2 * (P.densityBound : ℝ))) ≤ Real.log (max 1 (2 * (ρ0 : ℝ))) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
      (max_le_max le_rfl (by linarith))
  have hC := (K2_legal ρ0).Cκ_nonneg
  have := mul_le_mul_of_nonneg_left hlog hC
  linarith

/-- `E_*` does not read `C_E`. -/
theorem Estar_leg (C : ConstRec) (ρ0 : ℝ≥0) (P : DisorderLaw) (hρ : P.densityBound ≤ ρ0) :
    (K2g C ρ0).Estar P ≤ EstarB ρ0 := Estar_le ρ0 P hρ

/-- **The band cut** `ε ≤ exp(−(E_H + E_enc + E_*(ρ_0) + λ + log 12)/η)` (CP2 (7.5) line 2). -/
def eIIof (ρ0 : ℝ≥0) (Eenc : ℝ) : ℝ :=
  Real.exp (-(EHT + Eenc + EstarB ρ0 + lamT + Real.log 12) / ηT2)

/-- The band cut at a constant record (`η := ηT2g C`; `E_*` does not read `C_E`). -/
def eIIofg (C : ConstRec) (ρ0 : ℝ≥0) (Eenc : ℝ) : ℝ :=
  Real.exp (-(EHT + Eenc + EstarB ρ0 + lamT + Real.log 12) / ηT2g C)

example (ρ0 : ℝ≥0) (Eenc : ℝ) : eIIofg ConstRec.old ρ0 Eenc = eIIof ρ0 Eenc := rfl

theorem eIIofg_pos (C : ConstRec) (ρ0 : ℝ≥0) (Eenc : ℝ) : 0 < eIIofg C ρ0 Eenc := Real.exp_pos _

theorem rII_band_ofg {C : ConstRec} [Adm C] (ρ0 : ℝ≥0) (P : DisorderLaw) (hρ : P.densityBound ≤ ρ0)
    (fp : I1FRun.Params) (Eenc : ℝ) {εx γ : ℝ} (hx0 : 0 < εx) (hx : εx ≤ eIIofg C ρ0 Eenc)
    (hγ : (FTc ρ0 εx).InRange γ) :
    QPT2Cat.rII P (T2ofg C ρ0 fp Eenc) (FTc ρ0 εx) γ ≤ Real.exp (-lamT) / 12 := by
  unfold QPT2Cat.rII
  rw [kOf_T2ofg, K2g_η]
  have hε0 : 0 < epsOf γ := (eps_c hγ).1
  have hεx : epsOf γ ≤ eIIofg C ρ0 Eenc := (eps_lt_x hx0 hγ).le.trans hx
  change Real.exp (EHT + Eenc + (K2g C ρ0).Estar P) * epsOf γ ^ ηT2g C ≤ Real.exp (-lamT) / 12
  have h1 : Real.exp (EHT + Eenc + (K2g C ρ0).Estar P) ≤ Real.exp (EHT + Eenc + EstarB ρ0) :=
    Real.exp_le_exp.2 (by linarith [Estar_leg C ρ0 P hρ])
  have h2 : Real.exp (EHT + Eenc + EstarB ρ0) * epsOf γ ^ ηT2g C ≤ Real.exp (-lamT) / 12 :=
    rpow_small ηT2g_pos hε0 (by simpa [eIIofg] using hεx)
  have h3 : 0 ≤ epsOf γ ^ ηT2g C := (Real.rpow_pos_of_pos hε0 _).le
  calc Real.exp (EHT + Eenc + (K2g C ρ0).Estar P) * epsOf γ ^ ηT2g C
      ≤ Real.exp (EHT + Eenc + EstarB ρ0) * epsOf γ ^ ηT2g C := mul_le_mul_of_nonneg_right h1 h3
    _ ≤ _ := h2

theorem rII_band_FXg {C : ConstRec} [Adm C] (ρ0 : ℝ≥0) (P : DisorderLaw) (hρ : P.densityBound ≤ ρ0)
    (fp : I1FRun.Params) (Eenc : ℝ) {εx γ : ℝ} (hx0 : 0 < εx) (hx : εx ≤ eIIofg C ρ0 Eenc)
    (hγ : (FTc ρ0 (min (e26 ρ0) εx)).InRange γ) :
    QPT2Cat.rII P (T2ofg C ρ0 fp Eenc) (FTc ρ0 (min (e26 ρ0) εx)) γ ≤ Real.exp (-lamT) / 12 :=
  rII_band_ofg ρ0 P hρ fp Eenc (lt_min (e26_pos ρ0) hx0) ((min_le_right _ _).trans hx) hγ

theorem eIIof_pos (ρ0 : ℝ≥0) (Eenc : ℝ) : 0 < eIIof ρ0 Eenc := Real.exp_pos _

/-- **`r_II ≤ e^{−λ}/12`** on the range of any cut `FTc ρ_0 εx` with `εx ≤ eIIof ρ_0 Eenc`,
for every law with density bound `≤ ρ_0`. -/
theorem rII_band_of (ρ0 : ℝ≥0) (P : DisorderLaw) (hρ : P.densityBound ≤ ρ0)
    (fp : I1FRun.Params) (Eenc : ℝ) {εx γ : ℝ} (hx0 : 0 < εx) (hx : εx ≤ eIIof ρ0 Eenc)
    (hγ : (FTc ρ0 εx).InRange γ) :
    QPT2Cat.rII P (T2of ρ0 fp Eenc) (FTc ρ0 εx) γ ≤ Real.exp (-lamT) / 12 := by
  unfold QPT2Cat.rII
  rw [kOf_T2of, K2_η]
  have hε0 : 0 < epsOf γ := (eps_c hγ).1
  have hεx : epsOf γ ≤ eIIof ρ0 Eenc := (eps_lt_x hx0 hγ).le.trans hx
  change Real.exp (EHT + Eenc + (K2 ρ0).Estar P) * epsOf γ ^ ηT2 ≤ Real.exp (-lamT) / 12
  have h1 : Real.exp (EHT + Eenc + (K2 ρ0).Estar P) ≤ Real.exp (EHT + Eenc + EstarB ρ0) :=
    Real.exp_le_exp.2 (by linarith [Estar_le ρ0 P hρ])
  have h2 : Real.exp (EHT + Eenc + EstarB ρ0) * epsOf γ ^ ηT2 ≤ Real.exp (-lamT) / 12 :=
    rpow_small ηT2_pos hε0 (by simpa [eIIof] using hεx)
  have h3 : 0 ≤ epsOf γ ^ ηT2 := (Real.rpow_pos_of_pos hε0 _).le
  calc Real.exp (EHT + Eenc + (K2 ρ0).Estar P) * epsOf γ ^ ηT2
      ≤ Real.exp (EHT + Eenc + EstarB ρ0) * epsOf γ ^ ηT2 := mul_le_mul_of_nonneg_right h1 h3
    _ ≤ _ := h2

/-- **The band at the assembly's family** `FX ρ_0 εx = FTc ρ_0 (min (e26 ρ_0) εx)`
(`QXFinal.FX`, unfolded): any `0 < εx ≤ eIIof ρ_0 Eenc`. -/
theorem rII_band_FX (ρ0 : ℝ≥0) (P : DisorderLaw) (hρ : P.densityBound ≤ ρ0)
    (fp : I1FRun.Params) (Eenc : ℝ) {εx γ : ℝ} (hx0 : 0 < εx) (hx : εx ≤ eIIof ρ0 Eenc)
    (hγ : (FTc ρ0 (min (e26 ρ0) εx)).InRange γ) :
    QPT2Cat.rII P (T2of ρ0 fp Eenc) (FTc ρ0 (min (e26 ρ0) εx)) γ ≤ Real.exp (-lamT) / 12 :=
  rII_band_of ρ0 P hρ fp Eenc (lt_min (e26_pos ρ0) hx0) ((min_le_right _ _).trans hx) hγ

theorem exp_lam_div_le : Real.exp (-lamT) / 12 ≤ 1 / 2 := by
  have : Real.exp (-lamT) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [lamT_pos])
  linarith

end QPConstEx
