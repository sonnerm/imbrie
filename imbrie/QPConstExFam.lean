import imbrie.QPConstExRule
import imbrie.QPDFull
import imbrie.QPLadder

/-! # QPConstExFam · package CONST, rungs 2–3: `λ`, `τ_0`, the rule family, `Consts`

Round QA, package CONST, log `QP_CONST_log.md`. In the order of RS 1.1 / `i1z_constants_full.md` §4:

* `λ := 2 Ecount(MT) + 5` (RS 1.1 step 5; CP2 asks `λ > 2Ecount + 4`); `Ecount ≥ 0` from `hα`.
* `τ_0 := e^{−(λ+3)a_0} / (4(ρ_0 + 1))` (step 6; `ρ_0` an upper bound of the density), carried as
  an expression (`log10 τ_0 ≈ −5.95·10^{10}` at T\*: never a literal).
* the box parameters `bpT ρ_0`: `K_cmp = 12145`, `C_inv = 210` (T\*), `τ_0`, `κ_B = κ/2`, `k_0 = 1`.
* the basic cutoff `εb ρ_0 = min(δ_aux, (τ_0/(8G^{40}))², τ_0², τ_0/(936e^{41}G^{38}),
  q_ser e^{−C_invtΛᶜ}, 1/2)` (`G = growth 1`; the `ε`-rows of `LegalRunHyp`, see
  `QPConstExLegal`), `γb = εb^{162}`.
* **the rule family** `FT ρ_0`: `P γ = PT(|γ|^{1/162})`, `n γ` the prefix numbers with the same `ε`
  and `τ_0`, register `parT`, `D = QPDFull.Dfull` (canonical, Borel on all Hermitian blocks;
  was `Diag.spectral` until 2026-12-08, package DFULL), `plus = 0`, `C_cmp = 24506`, `C_dim = 434935`.
* **`consts`**: `Consts MT (FT ρ_0) P λ` for every `DisorderLaw P` with density bound `≤ ρ_0`;
  `gap_cutoff` with `γ_0 = min(γb, e^{−162 L_g})`, `L_g = (ν(C_dim+1) + C_cmp log C + λ + log 6)/(νκ_B)`.
* `band_of_le`: the `band` field of `SeedPrices` from `r_I, r_II ≤ e^{−λ}/12`, and `rpow_small`:
  `e^E ε^η ≤ e^{−λ}/12` for `ε ≤ e^{−(E+λ+log 12)/η}` (CP2's `r_I = e^{E_I}ε^{η_I}`, `r_II`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal

namespace QPConstEx

open ImbrieModel PX PX.SL
open ImbrieModel.Prefix.Inventory (growth)

/-! ## `λ` and `τ_0` -/

/-- **`λ = 2 Ecount + 5`** (fixed right after the machine). -/
def lamT : ℝ := 2 * MT.Ecount + 5

theorem lamT_gt : 2 * MT.Ecount < lamT := by unfold lamT; linarith

theorem lamT_pos : 0 < lamT := by unfold lamT; linarith [Ecount_nonneg]

/-- **`τ_0 = e^{−(λ+3)a_0}/(4(ρ_0+1))`** (RS 1.1 step 6). -/
def τT (ρ0 : ℝ≥0) : ℝ := Real.exp (-(lamT + 3) * (aT 1 : ℝ)) / (4 * ((ρ0 : ℝ) + 1))

theorem τT_pos (ρ0 : ℝ≥0) : 0 < τT ρ0 := by unfold τT; positivity

theorem τT_le (ρ0 : ℝ≥0) : τT ρ0 ≤ 1 / 4 := by
  unfold τT
  have h1 : Real.exp (-(lamT + 3) * (aT 1 : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [lamT_pos]) (Nat.cast_nonneg _)
  have h2 : (1 : ℝ) ≤ (ρ0 : ℝ) + 1 := by have := ρ0.2; linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The mask price: `2ρτ_0 ≤ ½e^{−(λ+3)a_0}` for every density bound `ρ ≤ ρ_0`. -/
theorem mask_le (ρ0 : ℝ≥0) {ρ : ℝ} (hρ : ρ ≤ ρ0) :
    2 * ρ * τT ρ0 ≤ Real.exp (-(lamT + 3) * (aT 1 : ℝ)) / 2 := by
  unfold τT
  set E := Real.exp (-(lamT + 3) * (aT 1 : ℝ))
  have hE : 0 < E := Real.exp_pos _
  have h1 : (0 : ℝ) < (ρ0 : ℝ) + 1 := by have := ρ0.2; positivity
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  have h2 : 2 * ρ * 2 ≤ 4 * ((ρ0 : ℝ) + 1) := by linarith [ρ0.2]
  calc 2 * ρ * E * 2 = 2 * ρ * 2 * E := by ring
    _ ≤ 4 * ((ρ0 : ℝ) + 1) * E := mul_le_mul_of_nonneg_right h2 hE.le
    _ = E * (4 * ((ρ0 : ℝ) + 1)) := by ring

/-! ## The basic cutoff -/

/-- `G = growth 1 = 8e^{12}`. -/
theorem growth_one_pos : 0 < growth 1 := lt_of_lt_of_le one_pos PX.SB.growth_one_ge

/-- (C-pre′) threshold: `(τ_0/(8G^{40}))²`. -/
def ePre (ρ0 : ℝ≥0) : ℝ := (τT ρ0 / (8 * growth 1 ^ 40)) ^ 2

/-- crowding threshold: `τ_0²`. -/
def eCrowd (ρ0 : ℝ≥0) : ℝ := τT ρ0 ^ 2

/-- prefix frame cost threshold: `τ_0/(936 e^{41} G^{38})`. -/
def eEll (ρ0 : ℝ≥0) : ℝ := τT ρ0 / (936 * Real.exp 41 * growth 1 ^ 38)

/-- The constant of the weak series: `C_w = 54·366³·K_sh`. -/
def Cw : ℝ := 54 * 366 ^ 3 * KshS

/-- The weak series threshold on `q_*`: `1/(8192 C_w e^{183})`. -/
def qSer : ℝ := 1 / (8192 * Cw * Real.exp 183)

/-- the weak series threshold on `ε`: `q_ser e^{−C_invtΛᶜ}`. -/
def eSer : ℝ := qSer * Real.exp (-(CinvtT * ΛT))

/-- **The basic cutoff on `ε`** (the `ε`-rows of `LegalRunHyp`, no `ν, C`). -/
def εb (ρ0 : ℝ≥0) : ℝ :=
  min (min (min δT (ePre ρ0)) (min (eCrowd ρ0) (eEll ρ0))) (min eSer (1 / 2))

theorem Cw_pos : 0 < Cw := by unfold Cw; have := KshS_pos; positivity

theorem qSer_pos : 0 < qSer := by unfold qSer; have := Cw_pos; positivity

theorem eSer_pos : 0 < eSer := by unfold eSer; have := qSer_pos; positivity

theorem εb_pos (ρ0 : ℝ≥0) : 0 < εb ρ0 := by
  have := τT_pos ρ0
  have := growth_one_pos
  have := δT_pos
  have := eSer_pos
  unfold εb ePre eCrowd eEll
  refine lt_min (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) (lt_min ?_ ?_) <;> positivity

theorem εb_le_δT (ρ0 : ℝ≥0) : εb ρ0 ≤ δT :=
  (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))

theorem εb_le_ePre (ρ0 : ℝ≥0) : εb ρ0 ≤ ePre ρ0 :=
  (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))

theorem εb_le_eCrowd (ρ0 : ℝ≥0) : εb ρ0 ≤ eCrowd ρ0 :=
  (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

theorem εb_le_eEll (ρ0 : ℝ≥0) : εb ρ0 ≤ eEll ρ0 :=
  (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

theorem εb_le_eSer (ρ0 : ℝ≥0) : εb ρ0 ≤ eSer :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem εb_le_half (ρ0 : ℝ≥0) : εb ρ0 ≤ 1 / 2 :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- `γ_b = ε_b^{162}`. -/
def γbT (ρ0 : ℝ≥0) : ℝ := εb ρ0 ^ (162 : ℝ)

theorem γbT_pos (ρ0 : ℝ≥0) : 0 < γbT ρ0 := Real.rpow_pos_of_pos (εb_pos ρ0) _

/-! ## The rule family -/

/-- The prefix numbers at `ε` (`τ_0` is the rule's: the prefix mask and the gate's mask agree). -/
def nT (ρ0 : ℝ≥0) (ε : ℝ) : Birth.Stage.Numerics := ⟨ε, κT, κBT, κT, δT, τT ρ0, 162, KshS, CresT⟩

/-- The box parameters: `K_cmp = 12145`, `C_inv = 210`, `τ_0`, `κ_B = κ/2`, `k_0 = 1`. -/
def bpT (ρ0 : ℝ≥0) : RP.BoxPar := ⟨12145, 210, τT ρ0, κBT, 1⟩

/-- **The rule family at T\*** for the density bound `ρ_0`. -/
def FT (ρ0 : ℝ≥0) : QPRun.RuleFam where
  P := fun γ => PT (epsOf γ)
  n := fun γ => nT ρ0 (epsOf γ)
  par := parT
  bp := bpT ρ0
  D := QPDFull.Dfull
  plus := fun _ _ => 0
  γb := γbT ρ0
  Ccmp := CcmpT
  Cdim := 434935

/-- In the range, `0 < ε < ε_b`. -/
theorem eps_of_inRange {ρ0 : ℝ≥0} {γ : ℝ} (h : (FT ρ0).InRange γ) :
    0 < epsOf γ ∧ epsOf γ < εb ρ0 :=
  ⟨epsOf_pos h.1, epsOf_lt (εb_pos ρ0) h.2⟩

/-! ## The gap inequality -/

/-- `√y ≤ y + 1`. -/
theorem sqrt_le_add_one {y : ℝ} (hy : 0 ≤ y) : Real.sqrt y ≤ y + 1 := by
  have h1 := Real.sq_sqrt hy
  have h2 : 0 ≤ (Real.sqrt y - 1 / 2) ^ 2 := sq_nonneg _
  have h3 : (Real.sqrt y - 1 / 2) ^ 2 = y - Real.sqrt y + 1 / 4 := by rw [sub_sq, h1]; ring
  linarith

/-- **The gap price at one scale** from one logarithmic condition on `ε`. -/
theorem gap_bound {Cd κ lam ν C ε : ℝ} {cc : ℕ} (hCd : 0 ≤ Cd) (hν : 0 < ν) (hC : 1 ≤ C)
    (hε0 : 0 < ε)
    (hlog : ν * (Cd + 1) + ν * κ * Real.log ε + cc * Real.log C + lam + Real.log 6 ≤ 0)
    (a : ℕ) (ha : 1 ≤ a) (n : ℕ) (hn : n ≤ cc * a) :
    QPMembers.gapThr Cd ε κ a ^ ν * C ^ n ≤ Real.exp (-lam * a) / 6 := by
  unfold QPMembers.gapThr
  set x : ℝ := (a : ℝ) with hxdef
  have hx : (1 : ℝ) ≤ x := by rw [hxdef]; exact_mod_cast ha
  have hs : Real.sqrt (Cd * x) + 1 ≤ Real.exp ((Cd + 1) * x) := by
    have h1 := sqrt_le_add_one (mul_nonneg hCd (by linarith : (0 : ℝ) ≤ x))
    have h2 := Real.add_one_le_exp (Cd * x + 1)
    have h3 : Real.exp (Cd * x + 1) ≤ Real.exp ((Cd + 1) * x) := by
      apply Real.exp_le_exp.2; linarith
    linarith
  have hs0 : 0 ≤ Real.sqrt (Cd * x) + 1 := by positivity
  have he0 : 0 ≤ ε ^ (κ * x) := (Real.rpow_pos_of_pos hε0 _).le
  rw [Real.mul_rpow hs0 he0]
  have hA : (Real.sqrt (Cd * x) + 1) ^ ν ≤ Real.exp (ν * ((Cd + 1) * x)) := by
    calc (Real.sqrt (Cd * x) + 1) ^ ν ≤ Real.exp ((Cd + 1) * x) ^ ν :=
          Real.rpow_le_rpow hs0 hs hν.le
      _ = Real.exp (ν * ((Cd + 1) * x)) := by rw [← Real.exp_mul]; ring_nf
  have hB : (ε ^ (κ * x)) ^ ν = Real.exp (Real.log ε * (κ * x * ν)) := by
    rw [← Real.rpow_mul hε0.le, Real.rpow_def_of_pos hε0]
  have hCn : C ^ n ≤ Real.exp ((cc * x) * Real.log C) := by
    have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
    have h1 : C ^ n ≤ C ^ (cc * a) := pow_le_pow_right₀ hC hn
    have h2 : C ^ (cc * a) = Real.exp (((cc * a : ℕ) : ℝ) * Real.log C) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [h2] at h1
    push_cast at h1
    exact h1
  have hpos1 : 0 ≤ (Real.sqrt (Cd * x) + 1) ^ ν := Real.rpow_nonneg hs0 _
  have hpos2 : 0 ≤ C ^ n := by positivity
  rw [hB]
  calc (Real.sqrt (Cd * x) + 1) ^ ν * Real.exp (Real.log ε * (κ * x * ν)) * C ^ n
      ≤ Real.exp (ν * ((Cd + 1) * x)) * Real.exp (Real.log ε * (κ * x * ν)) *
          Real.exp ((cc * x) * Real.log C) := by gcongr
    _ = Real.exp (x * (ν * (Cd + 1) + ν * κ * Real.log ε + cc * Real.log C)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-lam * x - Real.log 6) := by
        apply Real.exp_le_exp.2
        have h6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
        set T := ν * (Cd + 1) + ν * κ * Real.log ε + cc * Real.log C
        have hT : T + lam ≤ -Real.log 6 := by linarith
        have hmul : x * (T + lam) ≤ -Real.log 6 := by
          calc x * (T + lam) ≤ x * (-Real.log 6) := mul_le_mul_of_nonneg_left hT (by linarith)
            _ ≤ 1 * (-Real.log 6) := mul_le_mul_of_nonpos_right hx (by linarith)
            _ = -Real.log 6 := one_mul _
        linarith
    _ = Real.exp (-lam * x) / 6 := by
        rw [Real.exp_sub, Real.exp_log (by norm_num)]

/-- The threshold `L_g = (ν(C_dim+1) + C_cmp log C + λ + log 6)/(νκ_B)` on `log(1/ε)`. -/
def Lg (ν C : ℝ) : ℝ :=
  (ν * ((434935 : ℝ) + 1) + (CcmpT : ℝ) * Real.log C + lamT + Real.log 6) / (ν * κBT)

/-- **`gap_cutoff`** for the family: `γ_0 = min(γ_b, e^{−162 L_g})`. -/
theorem gap_cutoff (ρ0 : ℝ≥0) : ∀ ν C : ℝ, 0 < ν → 1 ≤ C → ∃ γ₀, 0 < γ₀ ∧ γ₀ ≤ (FT ρ0).γb ∧
    ∀ γ, 0 < |γ| → |γ| < γ₀ → QPLadder.GapIneq (FT ρ0) lamT ν C γ := by
  intro ν C hν hC
  refine ⟨min (γbT ρ0) (Real.exp (-(162 * Lg ν C))), lt_min (γbT_pos ρ0) (Real.exp_pos _),
    min_le_left _ _, ?_⟩
  intro γ hγ0 hγ k n hn
  have hε0 := epsOf_pos hγ0
  -- `log ε = log|γ|/162 ≤ −L_g`
  have hlogε : Real.log (epsOf γ) ≤ -Lg ν C := by
    unfold epsOf
    rw [Real.log_rpow hγ0]
    have h1 : Real.log |γ| < -(162 * Lg ν C) := by
      have := lt_of_lt_of_le hγ (min_le_right _ _)
      rw [← Real.exp_log hγ0] at this
      exact Real.exp_lt_exp.1 this
    have : (162 : ℝ)⁻¹ * Real.log |γ| ≤ (162 : ℝ)⁻¹ * -(162 * Lg ν C) := by
      apply mul_le_mul_of_nonneg_left h1.le (by norm_num)
    linarith
  have hνκ : 0 < ν * κBT := mul_pos hν κBT_pos
  have hlog : ν * ((434935 : ℝ) + 1) + ν * κBT * Real.log (epsOf γ) + (CcmpT : ℝ) * Real.log C +
      lamT + Real.log 6 ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left hlogε hνκ.le
    have e : ν * κBT * -Lg ν C =
        -(ν * ((434935 : ℝ) + 1) + (CcmpT : ℝ) * Real.log C + lamT + Real.log 6) := by
      unfold Lg; field_simp [κBT_pos.ne']
    linarith
  have ha : 1 ≤ aT (k + 1) := le_trans (by norm_num) (aT_ge k)
  exact gap_bound (by norm_num) hν hC hε0 hlog (aT (k + 1)) ha n hn

/-! ## `Consts` -/

/-- **The constants of package C** for every law with density bound `≤ ρ_0`. -/
theorem consts (ρ0 : ℝ≥0) (P : DisorderLaw) (hρ : P.densityBound ≤ ρ0) :
    QPLadder.Consts MT (FT ρ0) P lamT where
  sched_M := sched_M
  sched_P := fun _ _ => rfl
  G_ge := G_ge
  qp_le := qp_le
  p_eq := p_eq
  A_le := A_le
  Ag_ge := Ag_ge
  G_le := G_le
  d_org := d_org
  d_cmp := d_cmp
  d_pre := d_pre
  lam_gt := lamT_gt
  lam_nonneg := lamT_pos.le
  tau_pos := τT_pos ρ0
  mask_small := mask_le ρ0 (by exact_mod_cast hρ)
  coupling := fun γ _ => PT_coupling γ
  eps_pos := fun γ h => epsOf_pos h.1
  gap_cutoff := gap_cutoff ρ0

/-! ## The band (CP2 (7.5) lines 1–2, normalized) -/

/-- **`band` from `r_I, r_II ≤ e^{−λ}/12`.** -/
theorem band_of_le {lam rI rII : ℝ} (h1 : 0 ≤ rI) (h2 : 0 ≤ rII)
    (hI : rI ≤ Real.exp (-lam) / 12) (hII : rII ≤ Real.exp (-lam) / 12) :
    ∀ a : ℕ, 1 ≤ a → 2 * rI ^ a + 2 * rII ^ a ≤ Real.exp (-lam * a) / 3 := by
  intro a ha
  have key : ∀ r : ℝ, 0 ≤ r → r ≤ Real.exp (-lam) / 12 → r ^ a ≤ Real.exp (-lam * a) / 12 := by
    intro r h0 hr
    have hE : 0 < Real.exp (-lam) := Real.exp_pos _
    calc r ^ a ≤ (Real.exp (-lam) / 12) ^ a := pow_le_pow_left₀ h0 hr a
      _ = Real.exp (-lam) ^ a / 12 ^ a := by rw [div_pow]
      _ ≤ Real.exp (-lam) ^ a / 12 := by
          apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
          calc (12 : ℝ) = 12 ^ 1 := (pow_one _).symm
            _ ≤ 12 ^ a := pow_le_pow_right₀ (by norm_num) ha
      _ = Real.exp (-lam * a) / 12 := by
          rw [← Real.exp_nat_mul]; ring_nf
  have := key rI h1 hI
  have := key rII h2 hII
  linarith

/-- **`e^E ε^η ≤ e^{−λ}/12`** for `0 < ε ≤ e^{−(E + λ + log 12)/η}` (`η > 0`): the form of CP2's
`r_I = e^{E_I}ε^{η_I}`, `r_II = e^{E_II}ε^η`; a threshold on `ε` before `ν, C`. -/
theorem rpow_small {E η lam ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (h : ε ≤ Real.exp (-(E + lam + Real.log 12) / η)) :
    Real.exp E * ε ^ η ≤ Real.exp (-lam) / 12 := by
  have h1 : ε ^ η ≤ Real.exp (-(E + lam + Real.log 12) / η) ^ η :=
    Real.rpow_le_rpow hε.le h hη.le
  rw [← Real.exp_mul, div_mul_cancel₀ _ hη.ne'] at h1
  calc Real.exp E * ε ^ η ≤ Real.exp E * Real.exp (-(E + lam + Real.log 12)) := by gcongr
    _ = Real.exp (-lam) / 12 := by
        rw [← Real.exp_add, show E + -(E + lam + Real.log 12) = -lam - Real.log 12 by ring,
          Real.exp_sub, Real.exp_log (by norm_num)]

end QPConstEx
