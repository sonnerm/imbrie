import imbrie.QPConstExCI
import imbrie.QPConstExLegal
import imbrie.QPCISceneInter

/-! # QPConstExRate · package CONST3: `QPCI.RateHyp` at the comparison rate `μ_cmp`

Round QA, package **CONST3**, log `QP_CONST3_log.md`. CI2a's `QPCI.inter` needs
`QPCI.RateHyp F γ C K μ S` at `μ = μ_cmp = log(1/Γ̄)/(4·183)` (`QPConstExCI.μT`), which grows like
`log(1/ε)`. Each weak-series term carries `e^{μ C_ph p} q_*^p`; with `e^{183 μ} = Γ̄^{-1/4}` and
`q_* = D_* Γ ≤ Γ̄/4` (`C_norm ≥ 4D_*`) the product is `≤ (Γ̄^{3/4}/4)^p`, so the condition is an
`ε`-condition and **holds** (no obstruction): `rateHyp_X`, for every `S > 0`.
The cut is `eRate ρ_0 S` (positive); `εAll` combines it with CONST2's `εCI` under `min`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal

namespace QPConstExRate

open PX PX.SL QPConstEx QPConstExCI
open ImbrieModel.Prefix.Inventory (growth δstar)

/-! ## The cut -/

/-- **The rate cut**: `min(1/C_norm, 1/128, S/(512 C_w), τ_0/G^{38}, Sτ_0/(234 G^{38}))`. -/
def eRate (ρ0 : ℝ≥0) (S : ℝ) : ℝ :=
  min (min (1 / CnormT) (1 / 128)) (min (S / (512 * Cw))
    (min (τT ρ0 / growth 1 ^ 38) (S * τT ρ0 / (234 * growth 1 ^ 38))))

theorem eRate_pos (ρ0 : ℝ≥0) {S : ℝ} (hS : 0 < S) : 0 < eRate ρ0 S := by
  have hG := growth_one_pos
  have hτ := τT_pos ρ0
  have hC := Cw_pos
  have hN := CnormT_pos
  unfold eRate
  refine lt_min (lt_min (by positivity) (by norm_num)) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))

/-! ## Logarithmic facts at the comparison rate -/

/-- `e^{183μ}` and `μ ≥ 0`: for `0 < ε`, `C_norm ε ≤ 1`, `ε < 1`. -/
theorem mu_facts {ε : ℝ} (h0 : 0 < ε) (hN : CnormT * ε ≤ 1) (hlt : ε < 1) :
    0 ≤ μT ε ∧ μT ε * 183 ≤ 161 / 4 * (-Real.log ε) := by
  have hCn := CnormT_pos
  have hl0 : Real.log ε ≤ 0 := (Real.log_neg h0 hlt).le
  have hlogC : Real.log CnormT ≤ -Real.log ε := by
    have h1 : CnormT ≤ 1 / ε := by rw [le_div_iff₀ h0]; exact hN
    have := Real.log_le_log hCn h1
    rwa [one_div, Real.log_inv] at this
  have hlogC0 : 0 ≤ Real.log CnormT := Real.log_nonneg (by linarith [CnormT_ge])
  have hp161 : (0 : ℝ) < ε ^ ((162 : ℝ) - 1) := Real.rpow_pos_of_pos h0 _
  have hlogG : Real.log (GbarT ε) = Real.log CnormT + 161 * Real.log ε := by
    unfold GbarT
    rw [Real.log_mul hCn.ne' hp161.ne', Real.log_rpow h0]
    norm_num
  have hμ : μT ε = -(Real.log CnormT + 161 * Real.log ε) / (4 * 183) := by
    unfold μT
    rw [one_div, Real.log_inv, hlogG]
  rw [hμ]
  constructor
  · apply div_nonneg _ (by norm_num)
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    linarith

/-- `D_* ≤ C_norm/4`, so `q_* ≤ Γ̄/4`; with `C_norm ε ≤ 1`: `q_* ≤ ε^{160}/4 = e^{−160L}/4`. -/
theorem qstar_le {ε : ℝ} (h0 : 0 < ε) (hN : CnormT * ε ≤ 1) :
    (PT ε).qstar ≤ Real.exp (-160 * (-Real.log ε)) / 4 := by
  have hq : (PT ε).qstar = DsT * ε ^ ((162 : ℝ) - 1) := by
    unfold Params.qstar
    rw [PT_Λ]
    rfl
  have hD := (CnormT_ge_D).1
  have e1 : ε ^ ((162 : ℝ) - 1) = ε ^ (160 : ℝ) * ε := by
    rw [show (162 : ℝ) - 1 = 160 + 1 by norm_num, Real.rpow_add_one h0.ne']
  have hp160 : (0 : ℝ) ≤ ε ^ (160 : ℝ) := (Real.rpow_pos_of_pos h0 _).le
  have e2 : ε ^ (160 : ℝ) = Real.exp (-160 * (-Real.log ε)) := by
    rw [Real.rpow_def_of_pos h0]; congr 1; ring
  rw [hq, e1, ← e2]
  have hDpos := (by linarith [one_le_DsT] : (0 : ℝ) < DsT)
  calc DsT * (ε ^ (160 : ℝ) * ε) = (DsT * ε) * ε ^ (160 : ℝ) := by ring
    _ ≤ (1 / 4) * ε ^ (160 : ℝ) := by
        gcongr
        linarith [mul_le_mul_of_nonneg_right hD h0.le]
    _ = ε ^ (160 : ℝ) / 4 := by ring

/-- **`e^{183μ} q_* ≤ ε/4`.** -/
theorem Eq_le {ε : ℝ} (h0 : 0 < ε) (hN : CnormT * ε ≤ 1) (hlt : ε < 1) :
    Real.exp (μT ε * 183) * (PT ε).qstar ≤ ε / 4 := by
  obtain ⟨-, hm⟩ := mu_facts h0 hN hlt
  have hL : 0 ≤ -Real.log ε := by linarith [(Real.log_neg h0 hlt)]
  have hq := qstar_le h0 hN
  have hE : Real.exp (μT ε * 183) ≤ Real.exp (161 / 4 * (-Real.log ε)) := Real.exp_le_exp.2 hm
  have hq0 := PT_qstar_nonneg (ε := ε) h0
  have hε : ε = Real.exp (-(-Real.log ε)) := by
    rw [neg_neg, Real.exp_log h0]
  calc Real.exp (μT ε * 183) * (PT ε).qstar
      ≤ Real.exp (161 / 4 * (-Real.log ε)) * (Real.exp (-160 * (-Real.log ε)) / 4) :=
        mul_le_mul hE hq hq0 (Real.exp_pos _).le
    _ = Real.exp (161 / 4 * (-Real.log ε) + -160 * (-Real.log ε)) / 4 := by
        rw [← mul_div_assoc, ← Real.exp_add]
    _ ≤ Real.exp (-(-Real.log ε)) / 4 := by
        gcongr
        linarith
    _ = ε / 4 := by rw [← hε]

/-! ## The weak series at rate `μ` -/

/-- One term of the weak series at rate `μ`: `≤ C_w (2r)^{j+1} (1/2)^p`, `r = 128 e^{183μ} q_*`. -/
theorem weakTerm_le_mu {ε μ : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (j p : ℕ)
    (hr : 2 * (128 * Real.exp (μ * 183) * (PT ε).qstar) ≤ 1) :
    PX.weakTerm (PT ε) KT μ (1 + j) p ≤
      Cw * (2 * (128 * Real.exp (μ * 183) * (PT ε).qstar)) ^ (j + 1) * (1 / 2) ^ p := by
  have hq0 := PT_qstar_nonneg (ε := ε) h0
  set q := (PT ε).qstar with hqdef
  set E := Real.exp (μ * 183) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  set r := 128 * E * q with hrdef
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
  have hexp : Real.exp (μ * (PT ε).Cph * p) = E ^ p := by
    rw [hEdef, ← Real.exp_nat_mul]; congr 1; show μ * (183 : ℝ) * p = p * (μ * 183); ring
  have hPsh0 : 0 ≤ Count.Psh KT p := Count.Psh_nonneg KT KT_ok p
  have hqp : 0 ≤ q ^ p := pow_nonneg hq0 _
  have hCph : (PT ε).Cph = 183 := rfl
  rw [hexp, hCph]
  calc 2 * 183 * (p : ℝ) * E ^ p * (2 * Count.Psh KT p) * q ^ p
      ≤ 2 * 183 * ((p : ℝ) + 1) * E ^ p *
          (2 * (27 * KshS * ((p : ℝ) + 1) ^ 6 * 366 ^ 2)) * q ^ p := by
        gcongr; linarith
    _ = Cw * (((p : ℝ) + 1) ^ 7 * (E * q) ^ p) := by
        unfold Cw; rw [mul_pow]; ring
    _ ≤ Cw * ((2 ^ p) ^ 7 * (E * q) ^ p) := by
        have : 0 ≤ (E * q) ^ p := by positivity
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

/-- **The weak series at rate `μ`**: summable, with total `≤ S/2` once
`s = 2·128 e^{183μ} q_* ≤ 1/2` and `8 C_w s ≤ S`. -/
theorem series_mu {ε μ S : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    (hs : 2 * (128 * Real.exp (μ * 183) * (PT ε).qstar) ≤ 1 / 2)
    (hsC : 8 * Cw * (2 * (128 * Real.exp (μ * 183) * (PT ε).qstar)) ≤ S) :
    (∀ j, Summable fun p => PX.weakTerm (PT ε) KT μ (1 + j) p) ∧
    Summable (fun j => ∑' p, PX.weakTerm (PT ε) KT μ (1 + j) p) ∧
    (∑' j, ∑' p, PX.weakTerm (PT ε) KT μ (1 + j) p) ≤ S / 2 := by
  have hv := PT_valid h0 h1
  have hc := PT_compat ε
  have hq0 := PT_qstar_nonneg (ε := ε) h0
  have hCw := one_le_Cw
  set s := 2 * (128 * Real.exp (μ * 183) * (PT ε).qstar) with hsdef
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by linarith
  have hnn : ∀ j p, 0 ≤ PX.weakTerm (PT ε) KT μ (1 + j) p := fun j p =>
    PX.weakTerm_nonneg hv KT hc μ (1 + j) p
  have hle : ∀ j p, PX.weakTerm (PT ε) KT μ (1 + j) p ≤ Cw * s ^ (j + 1) * (1 / 2) ^ p :=
    fun j p => weakTerm_le_mu h0 h1 j p (by linarith)
  have hgeo : Summable fun p : ℕ => ((1 : ℝ) / 2) ^ p :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hin : ∀ j, Summable fun p => PX.weakTerm (PT ε) KT μ (1 + j) p := fun j =>
    Summable.of_nonneg_of_le (hnn j) (hle j) (hgeo.mul_left _)
  have hinle : ∀ j, ∑' p, PX.weakTerm (PT ε) KT μ (1 + j) p ≤ 2 * Cw * s ^ (j + 1) := by
    intro j
    calc ∑' p, PX.weakTerm (PT ε) KT μ (1 + j) p ≤ ∑' p : ℕ, Cw * s ^ (j + 1) * (1 / 2) ^ p :=
          (hin j).tsum_le_tsum (hle j) (hgeo.mul_left _)
      _ = 2 * Cw * s ^ (j + 1) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have hgs : Summable fun j : ℕ => s ^ j :=
    summable_geometric_of_lt_one hs0 (by linarith)
  have hout : Summable fun j : ℕ => 2 * Cw * s ^ (j + 1) := by
    refine (hgs.mul_left (2 * Cw * s)).congr fun j => ?_
    ring
  have hsum : Summable fun j => ∑' p, PX.weakTerm (PT ε) KT μ (1 + j) p :=
    Summable.of_nonneg_of_le (fun j => tsum_nonneg (hnn j)) hinle hout
  refine ⟨hin, hsum, ?_⟩
  calc (∑' j, ∑' p, PX.weakTerm (PT ε) KT μ (1 + j) p) ≤ ∑' j : ℕ, 2 * Cw * s ^ (j + 1) :=
        hsum.tsum_le_tsum hinle hout
    _ = 2 * Cw * s * (1 - s)⁻¹ := by
        have : ∀ j : ℕ, 2 * Cw * s ^ (j + 1) = (2 * Cw * s) * s ^ j := fun j => by ring
        simp_rw [this]
        rw [tsum_mul_left, tsum_geometric_of_lt_one hs0 (by linarith)]
    _ ≤ S / 2 := by
        have h1s : 0 < 1 - s := by linarith
        have hS0 : 0 ≤ S := (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hs0).trans hsC
        rw [mul_assoc, ← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ h1s]
        linarith [mul_nonneg hS0 (by linarith : (0 : ℝ) ≤ 1 / 2 - s)]

/-! ## The prefix frame cost at rate `μ` -/

/-- `|γ|/δ_* ≤ ε^{161}/τ_0` (sharper than `QPConstEx.arg_le`). -/
theorem arg_le161 (ρ0 : ℝ≥0) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    |(PT ε).γ| / δstar (nT ρ0 ε) ≤ ε ^ (161 : ℝ) / τT ρ0 := by
  show |ε ^ (162 : ℝ)| / (τT ρ0 * ε ^ κT) ≤ ε ^ (161 : ℝ) / τT ρ0
  have hτ := τT_pos ρ0
  have hk : 0 < ε ^ κT := Real.rpow_pos_of_pos h0 _
  rw [abs_of_nonneg (Real.rpow_nonneg h0.le _), div_le_div_iff₀ (by positivity) hτ]
  have e : ε ^ (162 : ℝ) = ε ^ ((162 : ℝ) - κT) * ε ^ κT := by
    rw [← Real.rpow_add h0]; simp
  have hle : ε ^ ((162 : ℝ) - κT) ≤ ε ^ (161 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge h0 h1 (by unfold κT; norm_num)
  rw [e]
  have : ε ^ ((162 : ℝ) - κT) * ε ^ κT * τT ρ0 ≤ ε ^ (161 : ℝ) * ε ^ κT * τT ρ0 := by gcongr
  linarith

/-- **The prefix frame cost at rate `μ_cmp`** `≤ S/2`. -/
theorem ℓpreL_mu (ρ0 : ℝ≥0) {ε S : ℝ} (h0 : 0 < ε) (hlt : ε < 1)
    (hN : CnormT * ε ≤ 1) (h4 : ε ≤ τT ρ0 / growth 1 ^ 38)
    (h5 : ε ≤ S * τT ρ0 / (234 * growth 1 ^ 38)) :
    PX.FC.ℓpreL (PT ε) (nT ρ0 ε) 1 (μT ε) ≤ S / 2 := by
  unfold PX.FC.ℓpreL
  rw [K_PT]
  set B := |(PT ε).γ| / δstar (nT ρ0 ε) with hBdef
  obtain ⟨hμ0, hμ⟩ := mu_facts h0 hN hlt
  have hL : 0 ≤ -Real.log ε := by linarith [(Real.log_neg h0 hlt)]
  have hG1 := PX.SB.growth_one_ge
  have hG := growth_one_pos
  have hτ := τT_pos ρ0
  have hB0 : 0 ≤ B := arg_nonneg ρ0 h0
  have hG38 : 0 < growth 1 ^ 38 := by positivity
  have hBb : B ≤ ε ^ (161 : ℝ) / τT ρ0 := arg_le161 ρ0 h0 hlt.le
  have h161 : ε ^ (161 : ℝ) = Real.exp (-161 * (-Real.log ε)) := by
    rw [Real.rpow_def_of_pos h0]; congr 1; ring
  have hε : ε = Real.exp (-(-Real.log ε)) := by
    rw [neg_neg, Real.exp_log h0]
  -- `e^{10L} ε^{161} ≤ ε`
  have hkey : Real.exp (10 * (-Real.log ε)) * ε ^ (161 : ℝ) ≤ ε := by
    rw [h161, ← Real.exp_add]
    calc Real.exp (10 * (-Real.log ε) + -161 * (-Real.log ε))
        ≤ Real.exp (-(-Real.log ε)) := Real.exp_le_exp.2 (by linarith)
      _ = ε := hε.symm
  have hε1 : ε ^ (161 : ℝ) ≤ ε := by
    calc ε ^ (161 : ℝ) ≤ ε ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h0 hlt.le (by norm_num)
      _ = ε := Real.rpow_one _
  have hGB : growth 1 ^ 38 * B ≤ 1 := by
    calc growth 1 ^ 38 * B ≤ growth 1 ^ 38 * (ε ^ (161 : ℝ) / τT ρ0) := by gcongr
      _ ≤ growth 1 ^ 38 * (ε / τT ρ0) := by gcongr
      _ = growth 1 ^ 38 * ε / τT ρ0 := by ring
      _ ≤ 1 := by
        rw [div_le_one hτ]
        rw [le_div_iff₀ hG38] at h4
        linarith
  have he10 : Real.exp (41 * μT ε) ≤ Real.exp (10 * (-Real.log ε)) := by
    apply Real.exp_le_exp.2
    linarith
  have hterm : ∀ m ∈ Finset.range 39, RF.ell 1 (μT ε) B m ≤ 3 * growth 1 ^ 38 * ε / τT ρ0 := by
    intro m hm
    have hm' : m ≤ 38 := by have := Finset.mem_range.mp hm; omega
    unfold RF.ell
    have hy0 : 0 ≤ growth 1 ^ m * B := by positivity
    have hy : growth 1 ^ m * B ≤ growth 1 ^ 38 * B := by gcongr
    have hy1 : growth 1 ^ m * B ≤ 1 := hy.trans hGB
    have hpow : (growth 1 ^ m * B) ^ (m + 1) ≤ growth 1 ^ m * B := by
      calc (growth 1 ^ m * B) ^ (m + 1) ≤ (growth 1 ^ m * B) ^ 1 :=
            pow_le_pow_of_le_one hy0 hy1 (by omega)
        _ = _ := pow_one _
    have hexp : Real.exp (μT ε * ((m : ℝ) + 3)) ≤ Real.exp (10 * (-Real.log ε)) := by
      refine le_trans (Real.exp_le_exp.2 ?_) he10
      have : (m : ℝ) ≤ 38 := by exact_mod_cast hm'
      linarith [mul_le_mul_of_nonneg_left (show (m : ℝ) + 3 ≤ 41 by linarith) hμ0]
    have hA : 1 * (growth 1 ^ m * B) ^ (m + 1) ≤ growth 1 ^ 38 * B := by
      rw [one_mul]; exact hpow.trans hy
    have hA0 : 0 ≤ 1 * (growth 1 ^ m * B) ^ (m + 1) := by positivity
    calc 3 * Real.exp (μT ε * ((m : ℝ) + 3)) * (1 * (growth 1 ^ m * B) ^ (m + 1))
        ≤ 3 * Real.exp (10 * (-Real.log ε)) * (growth 1 ^ 38 * B) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num)) hA hA0 (by positivity)
      _ ≤ 3 * Real.exp (10 * (-Real.log ε)) * (growth 1 ^ 38 * (ε ^ (161 : ℝ) / τT ρ0)) := by
          gcongr
      _ = 3 * growth 1 ^ 38 * (Real.exp (10 * (-Real.log ε)) * ε ^ (161 : ℝ)) / τT ρ0 := by ring
      _ ≤ 3 * growth 1 ^ 38 * ε / τT ρ0 := by gcongr
  calc ∑ m ∈ Finset.range 39, RF.ell 1 (μT ε) B m
      ≤ ∑ _m ∈ Finset.range 39, 3 * growth 1 ^ 38 * ε / τT ρ0 := Finset.sum_le_sum hterm
    _ = 117 * growth 1 ^ 38 * ε / τT ρ0 := by simp; ring
    _ ≤ S / 2 := by
        rw [div_le_iff₀ hτ]
        rw [le_div_iff₀ (by positivity)] at h5
        linarith

/-! ## The rate hypothesis at the family -/

/-- **The rate conditions at T\*** for `0 < ε ≤ eRate ρ_0 S`, `S > 0`, at `μ = μ_cmp`:
the three fields `series`, `series_sum`, `budget` of `RateHyp`/`LegalRunHypL`, and `0 ≤ μ`. -/
theorem rate_T (ρ0 : ℝ≥0) {S ε : ℝ} (_hS : 0 < S) (h0 : 0 < ε) (hε : ε ≤ eRate ρ0 S) :
    0 ≤ μT ε ∧
    (∀ j, Summable fun p => PX.weakTerm (PT ε) KT (μT ε) (1 + j) p) ∧
    Summable (fun j => ∑' p, PX.weakTerm (PT ε) KT (μT ε) (1 + j) p) ∧
    PX.FC.ℓpreL (PT ε) (nT ρ0 ε) 1 (μT ε) +
      ∑' j, ∑' p, PX.weakTerm (PT ε) KT (μT ε) (1 + j) p ≤ S := by
  have hN' : ε ≤ 1 / CnormT := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h128 : ε ≤ 1 / 128 := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : ε ≤ S / (512 * Cw) := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : ε ≤ τT ρ0 / growth 1 ^ 38 :=
    hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h5 : ε ≤ S * τT ρ0 / (234 * growth 1 ^ 38) :=
    hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hCn := CnormT_pos
  have hCw := Cw_pos
  have hN : CnormT * ε ≤ 1 := by rw [le_div_iff₀ hCn] at hN'; linarith
  have hlt : ε < 1 := by linarith
  obtain ⟨hμ0, -⟩ := mu_facts h0 hN hlt
  have hEq := Eq_le h0 hN hlt
  have h3' : 512 * Cw * ε ≤ S := by rw [le_div_iff₀ (by positivity)] at h3; linarith
  have hs : 2 * (128 * Real.exp (μT ε * 183) * (PT ε).qstar) ≤ 1 / 2 := by
    have : 2 * (128 * Real.exp (μT ε * 183) * (PT ε).qstar) =
        256 * (Real.exp (μT ε * 183) * (PT ε).qstar) := by ring
    rw [this]; linarith
  have hsC : 8 * Cw * (2 * (128 * Real.exp (μT ε * 183) * (PT ε).qstar)) ≤ S := by
    have : 8 * Cw * (2 * (128 * Real.exp (μT ε * 183) * (PT ε).qstar)) =
        2048 * Cw * (Real.exp (μT ε * 183) * (PT ε).qstar) := by ring
    rw [this]
    linarith [mul_le_mul_of_nonneg_left hEq (show (0 : ℝ) ≤ 2048 * Cw by linarith)]
  obtain ⟨hs1, hs2, hsum⟩ := series_mu h0 hlt hs hsC
  have hℓ := ℓpreL_mu ρ0 h0 hlt hN h4 h5
  exact ⟨hμ0, hs1, hs2, by linarith⟩

/-- **`QPCI.RateHyp` at CONST's family** at `μ = μ_cmp`, every `S > 0`, `C = 1`, `K = K_T`:
for `ε_x ≤ eRate ρ_0 S` and every `γ` of the range of `FX ρ_0 ε_x`. -/
theorem rateHyp_X (ρ0 : ℝ≥0) {S Crem εx γ : ℝ} (hS : 0 < S) (hx : 0 < εx)
    (hxc : εx ≤ eRate ρ0 S) (hγ : (QXFinal.FX ρ0 εx).InRange γ) :
    QPCI.RateHyp (QXFinal.FX ρ0 εx) γ 1 KT (cT S Crem (epsOf γ)).μ S := by
  have h0 : 0 < epsOf γ := epsOf_pos hγ.1
  have hlt : epsOf γ < εx := (eps_lt_x (QXFinal.FX_pos hx) hγ).trans_le (min_le_right _ _)
  obtain ⟨a, b, c, d⟩ := rate_T ρ0 hS h0 (hlt.le.trans hxc)
  exact ⟨a, b, c, d⟩

/-! ## Combination with CONST2's cut (`min`) -/

/-- **The combined cut** `min(εCI S C_rem, eRate ρ_0 S)`. -/
def εAll (ρ0 : ℝ≥0) (S Crem : ℝ) : ℝ := min (εCI S Crem) (eRate ρ0 S)

theorem εAll_pos (ρ0 : ℝ≥0) {S Crem : ℝ} (hS : 0 < S) (hC : 0 ≤ Crem) : 0 < εAll ρ0 S Crem :=
  lt_min (εCI_pos hC) (eRate_pos ρ0 hS)

end QPConstExRate
