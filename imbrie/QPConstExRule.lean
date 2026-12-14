import imbrie.QPConstExGeom
import imbrie.SLLegal

/-! # QPConstExRule · package CONST: the rule's state parameters at T\* (RS 1.1 steps 7–9), free `ε`

Round QA, package CONST, log `QP_CONST_log.md`. The `PX.Params` of the rule at T\* with a free
`ε` (`PT ε`), built as `SL.PS` (`SLLegal.lean`) with T\*'s geometry:

* `s = 3`, schedule `aT` (`a_pre = 22`, `a_0 = 40`), crowding from PX clock 1 (`k_c = 1`) with
  `β = 39/40` (T\*), so `a′_0 = 22`, `a′_k = ⌊39a_k/40⌋` and `β′ = 19/20` (`β′a_k ≤ a′_k` since
  `a_k ≥ 40 = 1/(β − β′)`);
* `C_ph = 183` (T\*; the row `(4/3)(s + G/(q_-β′)) = 182.33 ≤ C_ph`);
* `χ = Cutoff.witness`, `K_sh = Ksh χ` (the repository's cutoff; RS's Gevrey step has
  `Ksh ≤ 94.568`, T\* takes `95`), `K_e = 27`;
* `θ = min(10^{−12}, θ_0(K))`, `C_res = max(CresOf K θ, C_lo/16)`, `C_ref = 3 + c_+ + C_resσ_5`
  ((C-res), (C-lo), 6.45, as `SL`);
* **`C_invt = max(Cinvt(K.crowd 2), 200)`**: the `200` is Lean's (C-pre) `D̃_pre ≤ D_0` at
  `a_0 = 40`, `a_pre = 22` (`Σ_{j<40} log(24ej)/j ≤ 34 ≤ 200·log(22e)/22`), see `QPConstExLegal`;
  RS's formula alone gives `77.7` at T\*, below what Lean's (C-pre) needs (≈ 131);
* `Λᶜ = Σ log(ea′_k)/a′_k`, `δ_aux = θ e^{−C_invtΛᶜ}` ((C-aux) with equality);
* `κ = κ_pre = 5·10^{−6}`, `κ_B = κ/2` (T\*: `κ = 5.60·10^{−6}` from row 7.1; `5·10^{−6}` satisfies
  row 7.1 `κC_E + κ_BC_Σ = 0.2857 ≤ (1−ρ)/2 = 0.3201` with T\*'s `C_E`, `C_Σ`; row 7.1 is not a Lean
  field), `B = 162` (T\*; `3 + 3κ ≤ (B−1)(1−β) = 4.025`).

No value of `τ_0`, `λ`, `ε` is fixed here (they are in `QPConstExFam`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QPConstEx

open ImbrieModel PX PX.SL
open Birth.Stage (Cutoff)

/-! ## Counting constants -/

/-- Counting constants without `C_res` (for `θ_0(K)` and `CresOf`, which do not read it). -/
def KbT : Count.Consts := ⟨3, 183, 27, KshS, 0⟩

/-- A majorant of `C_res` that reads neither `θ` nor `C_res`
(`CresOf KbT θ ≤ 4 + 128·27·183³ K_sh` for `θ ≤ 10^{−12}`; `C_lo / 16` is the other branch). -/
def MresT : ℝ :=
  max (4 + 128 * 27 * 183 ^ 3 * KshS)
    (AHMultiplier.cost (AHMultiplier.residualBump Cutoff.witness) / 16)

/-- The term of `θ` that absorbs `C_res`: `486 C_res (K_sh θ)² < 1` by construction
(`QPBXTCCres`, 2026-12-08). -/
def θcT : ℝ := 1 / (32 * KshS * MresT)

/-- `θ = min(10^{−12}, 1/(32 K_sh M_res), 1/(1024 K_sh K_e C_ph^3))`. -/
def θT : ℝ := min (min RunInst.θ0 θcT) (Count.theta0 KbT)

theorem θT_pos : 0 < θT := by
  have hK := KshS_pos
  have hM : 0 < MresT := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hc : 0 < θcT := by unfold θcT; positivity
  unfold θT Count.theta0 KbT
  refine lt_min (lt_min RunInst.θ0_pos hc) ?_
  positivity

theorem θT_le : θT ≤ RunInst.θ0 := (min_le_left _ _).trans (min_le_left _ _)

theorem θT_le_small : θT ≤ 1 / 10 ^ 12 := θT_le

theorem θT_lt_one : θT < 1 := θT_le.trans_lt RunInst.θ0_lt

/-- `C_res = max(CresOf K θ, C_lo/16)` ((6.45) and (C-lo)). -/
def CresT : ℝ :=
  max (Count.CresOf KbT θT) (AHMultiplier.cost (AHMultiplier.residualBump Cutoff.witness) / 16)

def KT : Count.Consts := ⟨3, 183, 27, KshS, CresT⟩

def CrefT : ℝ := 3 + Count.cplus KT θT + CresT * Count.sig5 θT

/-- `C_invt = max(Cinvt(K.crowd 2), 200)` (`cfac = 2` with crowding; `200` for Lean's (C-pre)). -/
def CinvtT : ℝ := max (Count.Cinvt (KT.crowd 2)) 200

theorem CinvtT_ge : 200 ≤ CinvtT := le_max_right _ _

theorem CinvtT_ge_count : Count.Cinvt (KT.crowd 2) ≤ CinvtT := le_max_left _ _

theorem CresT_ge_two : 2 ≤ CresT := by
  refine le_trans ?_ (le_max_left _ _)
  have hθ : 0 ≤ θT := θT_pos.le
  have hX : 0 ≤ Count.Xi θT := tsum_nonneg fun _ => by positivity
  have hKs := KshS_pos.le
  have hY : 0 ≤ Count.Yc KbT θT := by unfold Count.Yc KbT; positivity
  have hc : 0 ≤ Count.cplus KbT θT := tsum_nonneg fun _ => by unfold KbT; positivity
  have hprod : 0 ≤ 2 * Count.Yc KbT θT * (6 + 2 * Count.cplus KbT θT) := by positivity
  unfold Count.CresOf
  linarith

theorem CrefT_nonneg : 0 ≤ CrefT := by
  have hθ : 0 ≤ θT := θT_pos.le
  have hc : 0 ≤ Count.cplus KT θT := tsum_nonneg fun _ => by unfold KT; positivity
  have hs : 0 ≤ Count.sig5 θT := tsum_nonneg fun _ => by positivity
  have := CresT_ge_two
  unfold CrefT; positivity

/-! ## The shell floor `a′` with `k_c = 1`, `β = 39/40` -/

/-- `a′_0 = a_pre = 22`, `a′_k = ⌊(39/40) a_k⌋` for `k ≥ 1`. -/
def ashT (k : ℕ) : ℕ := if k = 0 then aT 0 else ⌊(39 / 40 : ℝ) * aT k⌋₊

/-- `(19/20) a ≤ ⌊(39/40) a⌋` for `a ≥ 40`. -/
theorem floor_ge (a : ℕ) (ha : 40 ≤ a) : (19 / 20 : ℝ) * a ≤ (⌊(39 / 40 : ℝ) * a⌋₊ : ℝ) := by
  have h1 := Nat.lt_floor_add_one ((39 / 40 : ℝ) * a)
  have h2 : (40 : ℝ) ≤ a := by exact_mod_cast ha
  linarith

theorem ashT_ge (k : ℕ) : (19 / 20 : ℝ) * aT k ≤ ashT k := by
  unfold ashT
  split_ifs with h
  · have : (0 : ℝ) ≤ aT k := Nat.cast_nonneg _
    subst h; linarith
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    exact floor_ge _ (aT_ge k')

theorem ashT_pow (k : ℕ) : (4 / 3 : ℝ) ^ k ≤ ashT k := by
  have h1 := ashT_ge k
  have h2 := aT_ge_pow k
  have h3 : (4 / 3 : ℝ) ^ k ≤ (17 / 10 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h4 : (0 : ℝ) ≤ (17 / 10 : ℝ) ^ k := by positivity
  linarith

theorem one_le_ashT (k : ℕ) : 1 ≤ ashT k := by
  have h := ashT_pow k
  have : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  exact_mod_cast this.trans h

theorem ashT_summable :
    Summable fun k : ℕ => Real.log (Real.exp 1 * (ashT k : ℝ)) / (ashT k : ℝ) :=
  summable_of_ge ashT ashT_pow

theorem ashT_term_nonneg (k : ℕ) : 0 ≤ Real.log (Real.exp 1 * (ashT k : ℝ)) / (ashT k : ℝ) := by
  have h1 : (1 : ℝ) ≤ ashT k := by exact_mod_cast one_le_ashT k
  have h2 : (1 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  exact div_nonneg (Real.log_nonneg (one_le_mul_of_one_le_of_one_le h2 h1)) (by linarith)

/-- `Λᶜ = Σ_k log(e a′_k)/a′_k`. -/
def ΛT : ℝ := Count.Lam ashT

theorem ΛT_nonneg : 0 ≤ ΛT := tsum_nonneg ashT_term_nonneg

/-- `D_* = e^{C_invt Λᶜ} ≥ 1`. -/
theorem one_le_DT : 1 ≤ Real.exp (CinvtT * ΛT) := by
  rw [Real.one_le_exp_iff]
  have := CinvtT_ge; have := ΛT_nonneg
  positivity

/-- `δ_aux = θ exp(−C_invt Λᶜ)`, so `D_* δ_aux = θ` ((C-aux) with equality). -/
def δT : ℝ := θT * Real.exp (-(CinvtT * ΛT))

theorem δT_pos : 0 < δT := by unfold δT; have := θT_pos; positivity

theorem δT_le_θT : δT ≤ θT := by
  unfold δT
  have h : Real.exp (-(CinvtT * ΛT)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg (by linarith [CinvtT_ge]) ΛT_nonneg)
  have := θT_pos
  calc θT * _ ≤ θT * 1 := by gcongr
    _ = θT := mul_one _

theorem δT_lt_one : δT < 1 := δT_le_θT.trans_lt θT_lt_one

theorem exp_δT : Real.exp (CinvtT * ΛT) * δT = θT := by
  unfold δT
  rw [mul_left_comm, ← Real.exp_add]; simp

/-! ## The exponents -/

/-- `κ = κ_pre = 5·10^{−6}`. -/
def κT : ℝ := 5 / 10 ^ 6

/-- `κ_B = κ/2`. -/
def κBT : ℝ := κT / 2

theorem κT_pos : 0 < κT := by unfold κT; norm_num

theorem κBT_pos : 0 < κBT := by unfold κBT; have := κT_pos; positivity

/-! ## The family `PT ε` -/

/-- **The rule's state parameters at T\*** with a free `ε`: `s = 3`, `a = aT`, `C_ph = 183`,
`χ = Cutoff.witness`, `K_sh = Ksh χ`, `C_res`, `C_ref`, `C_invt` as above, `κ = 5·10^{−6}`,
`B = 162`, `β = 39/40`, `k_c = 1`, `δ_aux = δT`, `rq = 1`. -/
def PT (ε : ℝ) : Params where
  s := 3
  a := aT
  Cph := 183
  χ := Cutoff.witness
  Ksh := KshS
  Cres := CresT
  Cref := CrefT
  Cinvt := CinvtT
  κ := κT
  B := 162
  ε := ε
  β := 39 / 40
  kc := 1
  δaux := δT

theorem PT_a (ε : ℝ) : (PT ε).a = aT := rfl

theorem PT_kc (ε : ℝ) : (PT ε).kc = 1 := rfl

theorem PT_kc_ne_top (ε : ℝ) : (PT ε).kc ≠ ⊤ := by
  rw [PT_kc]; exact ENat.one_ne_top

theorem PT_ashell (ε : ℝ) (k : ℕ) : (PT ε).ashell k = ashT k := by
  unfold Params.ashell ashT
  rcases k with _ | k
  · have h : ¬ ((PT ε).kc ≤ ((0 : ℕ) : ℕ∞)) := by rw [PT_kc]; simp
    simp only [h, ↓reduceIte]
    rfl
  · have h : (PT ε).kc ≤ ((k + 1 : ℕ) : ℕ∞) := by
      rw [PT_kc]; exact_mod_cast Nat.succ_pos k
    simp only [h, ↓reduceIte, Nat.succ_ne_zero]
    rfl

theorem PT_Λ (ε : ℝ) : (PT ε).Λ = ΛT := by
  rw [Params.Λ_eq_Lam]; unfold ΛT; congr 1; funext k; exact PT_ashell ε k

/-- **The coupling of `PT (|γ|^{1/B})` is `|γ|`.** -/
theorem PT_coupling (γ : ℝ) : (PT (|γ| ^ (162 : ℝ)⁻¹)).γ = |γ| :=
  Real.rpow_inv_rpow (abs_nonneg γ) (by norm_num)

/-- The rule's `ε` at the coupling `γ`: `ε = |γ|^{1/B}`. -/
def epsOf (γ : ℝ) : ℝ := |γ| ^ (162 : ℝ)⁻¹

theorem epsOf_pos {γ : ℝ} (h : 0 < |γ|) : 0 < epsOf γ := Real.rpow_pos_of_pos h _

/-- `|γ| < e^{162} ⟹ ε < e` and in general `ε^{162} = |γ|`. -/
theorem epsOf_pow (γ : ℝ) : epsOf γ ^ (162 : ℝ) = |γ| :=
  Real.rpow_inv_rpow (abs_nonneg γ) (by norm_num)

/-- `ε(γ) < e₀` whenever `|γ| < e₀^{162}` (`e₀ > 0`). -/
theorem epsOf_lt {γ e₀ : ℝ} (he : 0 < e₀) (h : |γ| < e₀ ^ (162 : ℝ)) : epsOf γ < e₀ := by
  have h1 := Real.rpow_lt_rpow (abs_nonneg γ) h (by norm_num : (0 : ℝ) < (162 : ℝ)⁻¹)
  rwa [Real.rpow_rpow_inv he.le (by norm_num)] at h1

end QPConstEx
