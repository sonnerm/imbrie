import imbrie.QPConstExFam
import imbrie.FCGenHyp
import imbrie.FCCpre

/-! # QPConstExLegal · package CONST, rung 4: `LegalRunHyp` on the whole range (SoP D17)

Round QA, package CONST, log `QP_CONST_log.md`. **`legalT`**: for every density bound `ρ_0` and
every `0 < ε ≤ ε_b(ρ_0)`,

    FC.LegalRunHyp (PT ε) parT (nT ρ_0 ε) 1 θT (19/20) KT,

and **`legal_inRange`**: `FC.LegalRunHyp ((FT ρ_0).P γ) (FT ρ_0).par ((FT ρ_0).n γ) …` for every
`γ` of the range of the family. Field by field against `FC_R1_log.md`:

| field | how |
|---|---|
| `valid` | `PT_valid` (as `SL.PS_valid`; `a_{k+1} ≤ a_k + a′_k` from `q_+ < 2 − 1/40`) |
| `sched`, `eps` | `rfl` |
| `tau_pos`, `tau_le`, `kpre` | `τ_0 = e^{−(λ+3)a_0}/(4(ρ_0+1)) ∈ (0, 1/4]`, `κ_pre = 5·10^{−6}` |
| `profile` | `SB.witness_profile` (`C = 1`) |
| `small` | `ε ≤ (τ_0/(8G^{40}))²` and `κ_pre ≤ 1/2` |
| `cpre` | **`C_invt ≥ 200`** (Lean's (C-pre) at `a_0 = 40`, `a′_0 = 22`; `cpre_T`) |
| `small_θ`, `compat`, `ksh`, `margin` | as `SL.PS_small`, `SL.PS_compat`; `3 + 3κ ≤ 161/40` |
| `β'_pos`, `cph`, `beta` | `β′ = 19/20`, `182.33 ≤ 183`, `a_k ≥ 40` |
| `eps_aux`, `crowd_small` | `ε ≤ δ_aux`, `ε ≤ τ_0²` |
| `series`, `series_sum`, `budget` | `ε ≤ q_ser e^{−C_invtΛᶜ}` (weak series `≤ 1/8`) and `ε ≤ τ_0/(936e^{41}G^{38})` (prefix frame cost `ℓpre ≤ 1/8`) |
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal

namespace QPConstEx

open ImbrieModel PX PX.SL
open ImbrieModel.Prefix.Inventory (growth δstar)

/-! ## The ε-free fields -/

theorem aT_ge_lin (k : ℕ) : 22 + 15 * k ≤ aT k := by
  induction k with
  | zero => simp [aT]
  | succ k ih =>
    have h := (aT_ratio_nat k).1
    omega

/-- `a′_{1+j} ≥ j + 1`. -/
theorem ashT_ge_succ (j : ℕ) : j + 1 ≤ ashT (1 + j) := by
  have h1 := ashT_ge (1 + j)
  have h2 := aT_ge_lin (1 + j)
  have h3 : ((22 + 15 * (1 + j) : ℕ) : ℝ) ≤ aT (1 + j) := by exact_mod_cast h2
  push_cast at h3
  have : ((j : ℝ) + 1) ≤ ashT (1 + j) := by linarith
  exact_mod_cast this

theorem PT_valid {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : (PT ε).Valid where
  three_le_s := le_rfl
  one_le_a0 := by show 1 ≤ aT 0; simp [aT]
  a_mono := aT_strictMono
  a_step := fun k => by
    rw [PT_ashell]
    show aT (k + 1) ≤ aT k + ashT k
    rcases k with _ | k
    · simp [ashT, aT]
    · have h2 := (aT_ratio (k + 1)).2
      have h3 := ashT_ge (k + 1)
      have h4 : ((aT (k + 1 + 1) : ℕ) : ℝ) ≤ aT (k + 1) + ashT (k + 1) := by
        have : (0 : ℝ) ≤ aT (k + 1) := Nat.cast_nonneg _
        linarith
      exact_mod_cast h4
  β_pos := by show (0 : ℝ) < 39 / 40; norm_num
  β_lt_one := by show (39 / 40 : ℝ) < 1; norm_num
  δaux_pos := δT_pos
  δaux_le_one := δT_lt_one.le
  Cph := by show (3 : ℝ) ≤ 183; norm_num
  Ksh := by show (1 : ℝ) ≤ KshS; linarith [four_lt_KshS]
  Cres := CresT_ge_two
  Cref := CrefT_nonneg
  κ_pos := κT_pos
  one_lt_B := by show (1 : ℝ) < 162; norm_num
  ε_pos := h0
  ε_lt_one := h1

theorem PT_sched (ε : ℝ) : RS.Sched (PT ε) parT := ⟨rfl, fun _ => rfl⟩

theorem PT_compat (ε : ℝ) : (PT ε).Compat KT := by
  refine ⟨rfl, by show ((183 : ℕ) : ℝ) = 183; norm_num, rfl, rfl, ?_, ?_⟩
  · show ((27 : ℕ) : ℝ) = 3 * ((3 : ℕ) : ℝ) ^ 2; norm_num
  · rw [Params.cfac_of_ne_top _ (PT_kc_ne_top ε)]
    exact CinvtT_ge_count

theorem KT_ok : KT.Ok := by
  refine ⟨by simp [KT], by simp [KT], by simp [KT], ?_, ?_⟩
  · show (1 : ℝ) ≤ KshS; linarith [four_lt_KshS]
  · show (1 : ℝ) ≤ CresT; linarith [CresT_ge_two]

theorem PT_qstar_le {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    (PT ε).qstar ≤ Real.exp (CinvtT * ΛT) * ε := by
  have hΓ : (PT ε).Γ ≤ ε := by
    show ε ^ ((162 : ℝ) - 1) ≤ ε
    calc ε ^ ((162 : ℝ) - 1) ≤ ε ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge h0 h1.le (by norm_num)
      _ = ε := Real.rpow_one _
  unfold Params.qstar
  rw [PT_Λ]
  exact mul_le_mul_of_nonneg_left hΓ (Real.exp_pos _).le

theorem PT_qstar_nonneg {ε : ℝ} (h0 : 0 < ε) : 0 ≤ (PT ε).qstar := by
  unfold Params.qstar Params.Γ
  exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg h0.le _)

theorem PT_small {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (hδ : ε ≤ δT) : (PT ε).Small θT := by
  have hc := PT_compat ε
  have hth : θT ≤ Count.theta0 KT := min_le_right _ _
  have hres : Count.Yc KT θT * Count.sig5 θT ≤ 1 / 2 :=
    Count.cres_of_le_theta0 KT KT_ok θT_pos.le hth
  have hCres : Count.CresOf KT θT ≤ CresT := le_max_left _ _
  have hcl := Count.closing_of_ge KT KshS_pos.le θT_pos.le hres hCres
  refine ⟨θT_pos, θT_le.trans (by unfold RunInst.θ0; norm_num), ?_, ?_, ?_, ?_,
    fun _ => ?_, fun _ => ?_⟩
  · rw [Params.Y_eq _ KT hc, Params.cplus_eq _ KT hc]
    exact hcl
  · rw [Params.cplus_eq _ KT hc, Params.σ5_eq_sig5]
    exact le_rfl
  · have : (fun k => Real.log (Real.exp 1 * (PT ε).ashell k) / (PT ε).ashell k) =
        fun k => Real.log (Real.exp 1 * (ashT k : ℝ)) / (ashT k : ℝ) := by
      funext k; rw [PT_ashell]
    rw [this]; exact ashT_summable
  · calc (PT ε).qstar ≤ Real.exp (CinvtT * ΛT) * ε := PT_qstar_le h0 h1
      _ ≤ Real.exp (CinvtT * ΛT) * δT := mul_le_mul_of_nonneg_left hδ (Real.exp_pos _).le
      _ = θT := exp_δT
  · rw [PT_Λ]; exact exp_δT.le
  · have := le_max_right (Count.CresOf KbT θT)
      (AHMultiplier.cost (AHMultiplier.residualBump Birth.Stage.Cutoff.witness) / 16)
    show AHMultiplier.cost (AHMultiplier.residualBump Birth.Stage.Cutoff.witness) ≤ 16 * CresT
    unfold CresT; linarith

/-- `(4/3)(s + G/(q_-β′)) = 182.33 ≤ C_ph = 183` at `β′ = 19/20`. -/
theorem PT_cph (ε : ℝ) :
    4 / 3 * ((PP.sCells : ℝ) + parT.G / (parT.qm * (19 / 20))) ≤ (PT ε).Cph := by
  show 4 / 3 * ((PP.sCells : ℝ) + 216 / (17 / 10 * (19 / 20))) ≤ 183
  norm_num [PP.sCells]

theorem PT_beta (ε : ℝ) (j : ℕ) :
    (19 / 20 : ℝ) * parT.a (j + 1) ≤ ((PT ε).ashell (j + 1) : ℝ) := by
  rw [PT_ashell]; exact ashT_ge (j + 1)

theorem PT_margin (ε : ℝ) : 3 + 3 * (PT ε).κ ≤ ((PT ε).B - 1) * (1 - (PT ε).β) := by
  show 3 + 3 * κT ≤ ((162 : ℝ) - 1) * (1 - 39 / 40)
  unfold κT; norm_num

/-! ## (C-pre) in Lean's form -/

theorem K_PT (ε : ℝ) : SB.K (PT ε) = 39 := by show aT 1 - 1 = 39; rfl

theorem Dprev_PT (ε : ℝ) :
    (PT ε).Dprev 1 = Real.exp (CinvtT * Real.log (Real.exp 1 * 22) / 22) := by
  have ha : (PT ε).ashell 0 = 22 := by rw [PT_ashell]; rfl
  show (PT ε).Dprev 0 * Real.exp ((PT ε).Cinvt * Real.log (Real.exp 1 * ((PT ε).ashell 0 : ℕ)) /
    ((PT ε).ashell 0 : ℕ)) = _
  rw [ha]
  show (1 : ℝ) * Real.exp (CinvtT * Real.log (Real.exp 1 * ((22 : ℕ) : ℝ)) / ((22 : ℕ) : ℝ)) = _
  push_cast
  ring

theorem harm39 : ∑ j ∈ Finset.Icc (1 : ℕ) 39, (1 : ℝ) / j ≤ 426 / 100 := by
  have h1 : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / j =
      ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / j + 1 / (n + 1 : ℕ) := by
    intro n; rw [Finset.sum_Icc_succ_top (by omega)]
  simp only [h1, Finset.Icc_eq_empty (by omega : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty]
  norm_num

/-- **(C-pre)** `D̃_pre ≤ D_0` at `a_0 = 40`: `Σ_{j ≤ 39} log(24ej)/j ≤ 12 log 2 · H_39 ≤ 35.5`
against `C_invt log(22e)/22 ≥ 200·4/22 ≥ 36.3`. -/
theorem cpre_T (ε : ℝ) : I1YInvR.Dpre (PT ε) ≤ (PT ε).Dprev 1 := by
  unfold I1YInvR.Dpre
  rw [K_PT, I1YInvPJ.Dt_exp, Dprev_PT, Real.exp_le_exp]
  have hl2 := Real.log_two_lt_d9
  have he := Real.exp_one_lt_d9
  have he' := Real.exp_one_gt_d9
  have hterm : ∀ j ∈ Finset.Icc (1 : ℕ) 39,
      Real.log (24 * Real.exp 1 * j) / j ≤ (12 * Real.log 2) * ((1 : ℝ) / j) := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h1
    have hj2 : (j : ℝ) ≤ 39 := by exact_mod_cast h2
    have hb : 24 * Real.exp 1 * j ≤ 2 ^ 12 := by
      calc 24 * Real.exp 1 * j ≤ 24 * 3 * 39 := by gcongr; linarith
        _ ≤ 2 ^ 12 := by norm_num
    have := PX.FC.log_le_pow_two (by positivity) hb
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by push_cast at this; linarith) (by linarith)
  have hL : ∑ j ∈ Finset.Icc (1 : ℕ) 39, Real.log (24 * Real.exp 1 * (j : ℝ)) / (j : ℝ) ≤
      12 * Real.log 2 * (426 / 100) := by
    calc _ ≤ ∑ j ∈ Finset.Icc (1 : ℕ) 39, (12 * Real.log 2) * ((1 : ℝ) / j) :=
          Finset.sum_le_sum hterm
      _ = (12 * Real.log 2) * ∑ j ∈ Finset.Icc (1 : ℕ) 39, (1 : ℝ) / j := by
          rw [Finset.mul_sum]
      _ ≤ _ := by
          have : 0 ≤ 12 * Real.log 2 := by
            have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
          gcongr; exact harm39
  -- `log (22 e) ≥ 4`: `e^3 < 22`
  have h22 : (4 : ℝ) ≤ Real.log (Real.exp 1 * 22) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by norm_num), Real.log_exp]
    have : (3 : ℝ) ≤ Real.log 22 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      have h0 := Real.exp_pos 1
      calc Real.exp 1 ^ 3 ≤ (28 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ h0.le (by linarith) 3
        _ ≤ 22 := by norm_num
    linarith
  have hC := CinvtT_ge
  have hR : 200 * 4 / 22 ≤ CinvtT * Real.log (Real.exp 1 * 22) / 22 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul hC h22 (by norm_num) (by linarith)
  have hl2' : Real.log 2 < 0.6931471808 := hl2
  linarith

/-! ## The ε-rows -/

theorem τT_le_one (ρ0 : ℝ≥0) : τT ρ0 ≤ 1 := (τT_le ρ0).trans (by norm_num)

/-- **(C-pre′)** `8G^{40}ε ≤ τ_0ε^{κ_pre}` for `0 < ε ≤ (τ_0/(8G^{40}))²`. -/
theorem small_T (ρ0 : ℝ≥0) {ε : ℝ} (h0 : 0 < ε) (hε : ε ≤ ePre ρ0) :
    8 * growth 1 ^ (PT ε).a 1 * (PT ε).ε ≤ δstar (nT ρ0 ε) := by
  show 8 * growth 1 ^ aT 1 * ε ≤ τT ρ0 * ε ^ κT
  rw [aT_one]
  have hG := growth_one_pos
  have hτ := τT_pos ρ0
  set x := τT ρ0 / (8 * growth 1 ^ 40) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one (by positivity)]
    have : 1 ≤ growth 1 ^ 40 := one_le_pow₀ PX.SB.growth_one_ge
    linarith [τT_le_one ρ0]
  have hκ0 : 0 < κT := κT_pos
  have hκ1 : κT ≤ 1 / 2 := by unfold κT; norm_num
  have hsplit : ε = ε ^ (1 - κT) * ε ^ κT := by
    rw [← Real.rpow_add h0]; simp
  have hb : ε ^ (1 - κT) ≤ x := by
    calc ε ^ (1 - κT) ≤ (x ^ 2) ^ (1 - κT) :=
          Real.rpow_le_rpow h0.le hε (by linarith)
      _ = x ^ (2 * (1 - κT)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)
      _ = x := Real.rpow_one x
  have hk : 0 ≤ ε ^ κT := (Real.rpow_pos_of_pos h0 _).le
  calc 8 * growth 1 ^ 40 * ε = 8 * growth 1 ^ 40 * ε ^ (1 - κT) * ε ^ κT := by
        rw [mul_assoc (8 * growth 1 ^ 40) (ε ^ (1 - κT)) (ε ^ κT), ← hsplit]
    _ ≤ 8 * growth 1 ^ 40 * x * ε ^ κT := by gcongr
    _ = τT ρ0 * ε ^ κT := by
        rw [hx]; field_simp

theorem crowd_T (ρ0 : ℝ≥0) {ε : ℝ} (h0 : 0 < ε) (hε : ε ≤ eCrowd ρ0) :
    ((nT ρ0 ε).τ0⁻¹) ^ 3 * (2 * (PT ε).ε ^ 2) ≤ 1 := by
  show ((τT ρ0)⁻¹) ^ 3 * (2 * ε ^ 2) ≤ 1
  have hτ := τT_pos ρ0
  have hτ4 := τT_le ρ0
  have h2 : ε ^ 2 ≤ (τT ρ0 ^ 2) ^ 2 := pow_le_pow_left₀ h0.le hε 2
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
  calc 2 * ε ^ 2 ≤ 2 * (τT ρ0 ^ 2) ^ 2 := by linarith
    _ = 2 * τT ρ0 * τT ρ0 ^ 3 := by ring
    _ ≤ 1 * τT ρ0 ^ 3 := by gcongr; linarith
    _ = τT ρ0 ^ 3 * 1 := by ring

/-! ## The prefix frame cost -/

/-- `|γ|/δ_* ≤ ε/τ_0`. -/
theorem arg_le (ρ0 : ℝ≥0) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    |(PT ε).γ| / δstar (nT ρ0 ε) ≤ ε / τT ρ0 := by
  show |ε ^ (162 : ℝ)| / (τT ρ0 * ε ^ κT) ≤ ε / τT ρ0
  have hτ := τT_pos ρ0
  have hk : 0 < ε ^ κT := Real.rpow_pos_of_pos h0 _
  rw [abs_of_nonneg (Real.rpow_nonneg h0.le _), div_le_div_iff₀ (by positivity) hτ]
  have e : ε ^ (162 : ℝ) = ε ^ ((162 : ℝ) - κT) * ε ^ κT := by
    rw [← Real.rpow_add h0]; simp
  have hle : ε ^ ((162 : ℝ) - κT) ≤ ε := by
    calc ε ^ ((162 : ℝ) - κT) ≤ ε ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge h0 h1 (by unfold κT; norm_num)
      _ = ε := Real.rpow_one _
  rw [e]
  have : ε ^ ((162 : ℝ) - κT) * ε ^ κT * τT ρ0 ≤ ε * ε ^ κT * τT ρ0 := by gcongr
  linarith

theorem arg_nonneg (ρ0 : ℝ≥0) {ε : ℝ} (h0 : 0 < ε) : 0 ≤ |(PT ε).γ| / δstar (nT ρ0 ε) := by
  apply div_nonneg (abs_nonneg _)
  show 0 ≤ τT ρ0 * ε ^ κT
  have := τT_pos ρ0
  have := Real.rpow_pos_of_pos h0 κT
  positivity

/-- **The prefix frame cost** `ℓpre ≤ 1/8` for `ε ≤ τ_0/(936e^{41}G^{38})`. -/
theorem ℓpre_T (ρ0 : ℝ≥0) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (hε : ε ≤ eEll ρ0) :
    PX.FC.ℓpre (PT ε) (nT ρ0 ε) 1 ≤ 1 / 8 := by
  unfold PX.FC.ℓpre
  rw [K_PT]
  set B := |(PT ε).γ| / δstar (nT ρ0 ε) with hBdef
  have hB0 : 0 ≤ B := arg_nonneg ρ0 h0
  have hG1 := PX.SB.growth_one_ge
  have hG := growth_one_pos
  have hτ := τT_pos ρ0
  set b := 1 / (936 * Real.exp 41 * growth 1 ^ 38) with hb
  have hBb : B ≤ b := by
    calc B ≤ ε / τT ρ0 := arg_le ρ0 h0 h1
      _ ≤ eEll ρ0 / τT ρ0 := div_le_div_of_nonneg_right hε hτ.le
      _ = b := by unfold eEll; rw [hb]; field_simp
  have hGB : growth 1 ^ 38 * B ≤ 1 / (936 * Real.exp 41) := by
    calc growth 1 ^ 38 * B ≤ growth 1 ^ 38 * b := by gcongr
      _ = 1 / (936 * Real.exp 41) := by rw [hb]; field_simp
  have he41 : 1 ≤ Real.exp 41 := by rw [Real.one_le_exp_iff]; norm_num
  have hGB1 : growth 1 ^ 38 * B ≤ 1 := by
    refine hGB.trans ?_
    rw [div_le_one (by positivity)]; linarith
  have hterm : ∀ m ∈ Finset.range 39, RF.ell 1 1 B m ≤ 1 / 312 := by
    intro m hm
    have hm' : m ≤ 38 := by have := Finset.mem_range.mp hm; omega
    unfold RF.ell
    have hy0 : 0 ≤ growth 1 ^ m * B := by positivity
    have hy : growth 1 ^ m * B ≤ growth 1 ^ 38 * B := by
      gcongr
    have hy1 : growth 1 ^ m * B ≤ 1 := hy.trans hGB1
    have hpow : (growth 1 ^ m * B) ^ (m + 1) ≤ growth 1 ^ m * B := by
      calc (growth 1 ^ m * B) ^ (m + 1) ≤ (growth 1 ^ m * B) ^ 1 :=
            pow_le_pow_of_le_one hy0 hy1 (by omega)
        _ = _ := pow_one _
    have hexp : Real.exp (1 * ((m : ℝ) + 3)) ≤ Real.exp 41 := by
      apply Real.exp_le_exp.2
      have : (m : ℝ) ≤ 38 := by exact_mod_cast hm'
      linarith
    calc 3 * Real.exp (1 * ((m : ℝ) + 3)) * (1 * (growth 1 ^ m * B) ^ (m + 1))
        ≤ 3 * Real.exp 41 * (growth 1 ^ 38 * B) := by
          have hA : 1 * (growth 1 ^ m * B) ^ (m + 1) ≤ growth 1 ^ 38 * B := by
            rw [one_mul]; exact hpow.trans hy
          have : 0 ≤ 1 * (growth 1 ^ m * B) ^ (m + 1) := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num)) hA this (by positivity)
      _ ≤ 3 * Real.exp 41 * (1 / (936 * Real.exp 41)) := by gcongr
      _ = 1 / 312 := by field_simp; norm_num
  calc ∑ m ∈ Finset.range 39, RF.ell 1 1 B m ≤ ∑ _m ∈ Finset.range 39, (1 / 312 : ℝ) :=
        Finset.sum_le_sum hterm
    _ = 1 / 8 := by simp; norm_num

/-! ## The weak series -/

theorem KshS_ge_one : 1 ≤ KshS := by linarith [four_lt_KshS]

theorem one_le_Cw : 1 ≤ Cw := by
  unfold Cw; have := KshS_ge_one; linarith

/-- One term of the weak series: `≤ C_w (2r)^{j+1} (1/2)^p`, `r = 128e^{183}q`. -/
theorem weakTerm_le {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (j p : ℕ)
    (hr : 2 * (128 * Real.exp 183 * (PT ε).qstar) ≤ 1) :
    PX.weakTerm (PT ε) KT 1 (1 + j) p ≤
      Cw * (2 * (128 * Real.exp 183 * (PT ε).qstar)) ^ (j + 1) * (1 / 2) ^ p := by
  have hq0 := PT_qstar_nonneg (ε := ε) h0
  set q := (PT ε).qstar with hqdef
  set r := 128 * Real.exp 183 * q with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hCw := one_le_Cw
  unfold PX.weakTerm
  rw [PT_ashell, Params.cfac_of_ne_top _ (PT_kc_ne_top ε), Count.Psh_crowd]
  split_ifs with h
  swap
  · positivity
  have hjp : j + 1 ≤ p := (ashT_ge_succ j).trans h
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hp2 : (p : ℝ) + 1 ≤ 2 ^ p := by
    have := Nat.lt_two_pow_self (n := p)
    exact_mod_cast this
  have hPsh : Count.Psh KT p ≤ 27 * KshS * ((p : ℝ) + 1) ^ 6 * 366 ^ 2 := by
    unfold Count.Psh KT
    simp only
    have : (2 * ((183 : ℕ) : ℝ) * p + 1) ^ 2 ≤ 366 ^ 2 * ((p : ℝ) + 1) ^ 2 := by
      push_cast
      have h' : 2 * (183 : ℝ) * p + 1 ≤ 366 * ((p : ℝ) + 1) := by linarith
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h' 2
    have hK := KshS_pos
    calc KshS * ((27 : ℕ) : ℝ) * ((p : ℝ) + 1) ^ 4 * (2 * ((183 : ℕ) : ℝ) * p + 1) ^ 2
        ≤ KshS * 27 * ((p : ℝ) + 1) ^ 4 * (366 ^ 2 * ((p : ℝ) + 1) ^ 2) := by
          push_cast; gcongr; push_cast at this; exact this
      _ = 27 * KshS * ((p : ℝ) + 1) ^ 6 * 366 ^ 2 := by ring
  have hexp : Real.exp (1 * (PT ε).Cph * p) = Real.exp 183 ^ p := by
    rw [← Real.exp_nat_mul]; congr 1; show 1 * (183 : ℝ) * p = p * 183; ring
  have hPsh0 : 0 ≤ Count.Psh KT p := Count.Psh_nonneg KT KT_ok p
  have hqp : 0 ≤ q ^ p := pow_nonneg hq0 _
  have hCph : (PT ε).Cph = 183 := rfl
  rw [hexp, hCph]
  calc 2 * 183 * (p : ℝ) * Real.exp 183 ^ p * (2 * Count.Psh KT p) * q ^ p
      ≤ 2 * 183 * ((p : ℝ) + 1) * Real.exp 183 ^ p *
          (2 * (27 * KshS * ((p : ℝ) + 1) ^ 6 * 366 ^ 2)) * q ^ p := by
        gcongr; linarith
    _ = Cw * (((p : ℝ) + 1) ^ 7 * (Real.exp 183 * q) ^ p) := by
        unfold Cw; rw [mul_pow]; ring
    _ ≤ Cw * ((2 ^ p) ^ 7 * (Real.exp 183 * q) ^ p) := by
        have : 0 ≤ (Real.exp 183 * q) ^ p := by positivity
        gcongr
    _ = Cw * r ^ p := by
        congr 1
        rw [hrdef, ← pow_mul, mul_comm p 7, pow_mul, ← mul_pow, ← mul_assoc]
        norm_num
    _ = Cw * ((2 * r) ^ p * (1 / 2) ^ p) := by
        rw [← mul_pow]; congr 2; ring
    _ ≤ Cw * ((2 * r) ^ (j + 1) * (1 / 2) ^ p) := by
        have : (2 * r) ^ p ≤ (2 * r) ^ (j + 1) :=
          pow_le_pow_of_le_one (by positivity) hr hjp
        have : (0 : ℝ) ≤ (1 / 2) ^ p := by positivity
        gcongr
    _ = _ := by ring

/-- **The weak series** (`series`, `series_sum`, the half of `budget`): for `q_* ≤ q_ser`. -/
theorem series_T {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (hε : ε ≤ eSer) :
    (∀ j, Summable fun p => PX.weakTerm (PT ε) KT 1 (1 + j) p) ∧
    Summable (fun j => ∑' p, PX.weakTerm (PT ε) KT 1 (1 + j) p) ∧
    (∑' j, ∑' p, PX.weakTerm (PT ε) KT 1 (1 + j) p) ≤ 1 / 8 := by
  have hv := PT_valid h0 h1
  have hc := PT_compat ε
  have hq0 := PT_qstar_nonneg (ε := ε) h0
  have hCw := one_le_Cw
  have hq : (PT ε).qstar ≤ qSer := by
    calc (PT ε).qstar ≤ Real.exp (CinvtT * ΛT) * ε := PT_qstar_le h0 h1
      _ ≤ Real.exp (CinvtT * ΛT) * eSer := mul_le_mul_of_nonneg_left hε (Real.exp_pos _).le
      _ = qSer := by unfold eSer; rw [mul_left_comm, ← Real.exp_add]; simp
  set s := 2 * (128 * Real.exp 183 * (PT ε).qstar) with hsdef
  have hs0 : 0 ≤ s := by positivity
  have hsC : Cw * s ≤ 1 / 32 := by
    have : 128 * Real.exp 183 * (PT ε).qstar ≤ 128 * Real.exp 183 * qSer := by gcongr
    have e : 128 * Real.exp 183 * qSer = 1 / (64 * Cw) := by
      unfold qSer; field_simp; ring
    rw [hsdef]
    have hCw0 : 0 < Cw := by linarith
    calc Cw * (2 * (128 * Real.exp 183 * (PT ε).qstar)) ≤ Cw * (2 * (1 / (64 * Cw))) := by
          gcongr; linarith
      _ = 1 / 32 := by field_simp; norm_num
  have hs : s ≤ 1 / 32 := by
    calc s = 1 * s := (one_mul s).symm
      _ ≤ Cw * s := mul_le_mul_of_nonneg_right hCw hs0
      _ ≤ 1 / 32 := hsC
  have hs1 : s ≤ 1 := by linarith
  have hnn : ∀ j p, 0 ≤ PX.weakTerm (PT ε) KT 1 (1 + j) p := fun j p =>
    PX.weakTerm_nonneg hv KT hc 1 (1 + j) p
  have hle : ∀ j p, PX.weakTerm (PT ε) KT 1 (1 + j) p ≤ Cw * s ^ (j + 1) * (1 / 2) ^ p :=
    fun j p => weakTerm_le h0 h1 j p hs1
  have hgeo : Summable fun p : ℕ => ((1 : ℝ) / 2) ^ p :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hin : ∀ j, Summable fun p => PX.weakTerm (PT ε) KT 1 (1 + j) p := fun j =>
    Summable.of_nonneg_of_le (hnn j) (hle j) (hgeo.mul_left _)
  have hinle : ∀ j, ∑' p, PX.weakTerm (PT ε) KT 1 (1 + j) p ≤ 2 * Cw * s ^ (j + 1) := by
    intro j
    calc ∑' p, PX.weakTerm (PT ε) KT 1 (1 + j) p ≤ ∑' p : ℕ, Cw * s ^ (j + 1) * (1 / 2) ^ p :=
          (hin j).tsum_le_tsum (hle j) (hgeo.mul_left _)
      _ = 2 * Cw * s ^ (j + 1) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have hgs : Summable fun j : ℕ => s ^ j :=
    summable_geometric_of_lt_one hs0 (by linarith)
  have hout : Summable fun j : ℕ => 2 * Cw * s ^ (j + 1) := by
    refine (hgs.mul_left (2 * Cw * s)).congr fun j => ?_
    ring
  have hsum : Summable fun j => ∑' p, PX.weakTerm (PT ε) KT 1 (1 + j) p :=
    Summable.of_nonneg_of_le (fun j => tsum_nonneg (hnn j)) hinle hout
  refine ⟨hin, hsum, ?_⟩
  calc (∑' j, ∑' p, PX.weakTerm (PT ε) KT 1 (1 + j) p) ≤ ∑' j : ℕ, 2 * Cw * s ^ (j + 1) :=
        hsum.tsum_le_tsum hinle hout
    _ = 2 * Cw * s * (1 - s)⁻¹ := by
        have : ∀ j : ℕ, 2 * Cw * s ^ (j + 1) = (2 * Cw * s) * s ^ j := fun j => by ring
        simp_rw [this]
        rw [tsum_mul_left, tsum_geometric_of_lt_one hs0 (by linarith)]
    _ ≤ 1 / 8 := by
        have h1s : 0 < 1 - s := by linarith
        rw [mul_assoc, ← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ h1s]
        linarith

/-! ## The bundle -/

/-- **`LegalRunHyp` at T\* for every `0 < ε ≤ ε_b(ρ_0)`** (`C = 1`, `θ_0 = θT`, `β′ = 19/20`,
`K = KT`). -/
theorem legalT (ρ0 : ℝ≥0) {ε : ℝ} (h0 : 0 < ε) (hε : ε ≤ εb ρ0) :
    PX.FC.LegalRunHyp (PT ε) parT (nT ρ0 ε) 1 θT (19 / 20) KT := by
  have h1 : ε < 1 := lt_of_le_of_lt (hε.trans (εb_le_half ρ0)) (by norm_num)
  have hδ : ε ≤ δT := hε.trans (εb_le_δT ρ0)
  obtain ⟨hs1, hs2, hβ⟩ := series_T h0 h1 (hε.trans (εb_le_eSer ρ0))
  have hℓ := ℓpre_T ρ0 h0 h1.le (hε.trans (εb_le_eEll ρ0))
  exact
    { valid := PT_valid h0 h1
      sched := PT_sched ε
      eps := rfl
      tau_pos := τT_pos ρ0
      tau_le := τT_le_one ρ0
      kpre := κT_pos.le
      profile := PX.SB.witness_profile
      small := small_T ρ0 h0 (hε.trans (εb_le_ePre ρ0))
      cpre := cpre_T ε
      small_θ := PT_small h0 h1 hδ
      compat := PT_compat ε
      β'_pos := by norm_num
      cph := PT_cph ε
      beta := PT_beta ε
      ksh := le_rfl
      margin := PT_margin ε
      eps_aux := hδ
      crowd_small := crowd_T ρ0 h0 (hε.trans (εb_le_eCrowd ρ0))
      series := hs1
      series_sum := hs2
      budget := by linarith }

/-- **`LegalRunHyp (F.P γ) …` for every `γ` of the range** (SoP D17 at T\*). -/
theorem legal_inRange (ρ0 : ℝ≥0) {γ : ℝ} (hγ : (FT ρ0).InRange γ) :
    PX.FC.LegalRunHyp ((FT ρ0).P γ) (FT ρ0).par ((FT ρ0).n γ) 1 θT (19 / 20) KT :=
  legalT ρ0 (eps_of_inRange hγ).1 (eps_of_inRange hγ).2.le

end QPConstEx
