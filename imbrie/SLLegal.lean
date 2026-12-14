import imbrie.RPPrefix
import imbrie.SBInstance
import imbrie.SBStart
import imbrie.PZAdmitted
import imbrie.PZSharpness

/-! # SL · one parameter set legal for the rule in every respect that Lean states

`SJ.PJ` is legal only in the register schedule (`C_ph = 3`, `K_sh = 1`, `k_c = ⊤`). Here one
family `PS ε` and one register `parS` satisfy, together (`legal_family`, `legal_params`):

* `SB.Hyp` (with `nS ε`: `κ_pre = 1/4`, `τ_0 = 1/2`; `C = 1`, the cutoff `Cutoff.witness`),
  `Valid`, `Small θS`, `Compat KS`, `Sched`;
* the `C_ph` hypothesis of `RP.ruleRunS_isLong_iff` at `β′ = 7/8`:
  `(4/3)(s + G/(q_- β′)) = 2588/7 ≈ 369.7 ≤ C_ph = 370`, and its `hβa`: `β′ a_j ≤ a′_j`;
* `PZ.Ksh χ ≤ K_sh` (with equality: `K_sh := Ksh χ`, `> 4` by `PZ.four_lt_Ksh`);
* crowding from the first regular clock: `k_c = 1` (PX clock 1 = the register's `Strong_0`);
* `PZ.CCrowd` (`3 + 3κ ≤ (B−1)(1−β)`, `ε ≤ δ_aux`, `2ε² ≤ 1`).

The numbers: `s = 3`, schedule `aS = 4·aP = 12, 16, 24, 32, 48, 64, …` (`a_pre = 12`, `a_0 = 16`),
`β = 15/16`, `β′ = 7/8`, `κ = 1/4`, `B = 64`, `C_ph = 370`, `K_sh = Ksh χ`, `K_e = 27`,
`θ = min(10^{−12}, θ_0(K))`, `C_res = max(CresOf, C_lo/16)`, `C_ref = 3 + c_+ + C_res σ_5`,
`C_invt = Cinvt(K.crowd 2)`, `δ_aux = θ exp(−C_invt Λᶜ)`, `0 < ε ≤ εS = min(δ_aux, (32 G^{16})^{−4})`.
Register `parS`: `p = 4/3` (`< √2`), `q_- = 4/3`, `q_+ = 3/2`, `K_0 = 7`, `D_0 = 25`, `C_0 = 40`,
`G = 320`, `A = 10^5`. -/

noncomputable section
open scoped Classical

namespace PX.SL

open ImbrieModel PX.RS PX.RP.NVP PX.SB
open Birth.Stage (Numerics Cutoff)
open ImbrieModel.Prefix.Inventory (growth δstar)

/-! ## The schedule `aS = 4·aP` -/

/-- `12, 16, 24, 32, 48, 64, 96, …`: `a_pre = 12`, `a_0 = 16`, ratios `4/3`, `3/2`. -/
def aS (n : ℕ) : ℕ := 4 * aP n

theorem aS_ratio (n : ℕ) :
    (4 / 3 : ℝ) * aS n ≤ aS (n + 1) ∧ (aS (n + 1) : ℝ) ≤ 3 / 2 * aS n := by
  have h := aP_ratio n
  unfold aS; push_cast
  constructor <;> linarith [h.1, h.2]

theorem aS_pos (n : ℕ) : 0 < aS n := Nat.mul_pos (by norm_num) (parP1.a_pos n)

theorem aS_strictMono : StrictMono aS := fun m n h => by
  have := aP_strictMono h; unfold aS; omega

theorem aS_zero : aS 0 = 12 := by simp [aS, aP]

theorem aS_one : aS 1 = 16 := by rw [aS, aP_one]

theorem aS_ge (k : ℕ) (hk : 1 ≤ k) : 16 ≤ aS k := aS_one ▸ aS_strictMono.monotone hk

theorem aP_ge (n : ℕ) : (4 / 3 : ℝ) ^ n ≤ aP n := rpnv_aP_ge n

/-! ## The register `parS` (`p = 4/3`) -/

theorem Cp_four_thirds : PP.Cp (4 / 3) ≤ 14 := by
  unfold PP.Cp
  have hpos : 0 < (2 : ℝ) ^ (1 - (4 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hcube : ((2 : ℝ) ^ (1 - (4 : ℝ) / 3)) ^ 3 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  set x := (2 : ℝ) ^ (1 - (4 : ℝ) / 3)
  have hle : x ≤ 4 / 5 := by
    by_contra h
    have h1 : 0 < x - 4 / 5 := by linarith [not_le.1 h]
    have h2 : 0 < x ^ 2 + 4 / 5 * x + 16 / 25 := by positivity
    have h3 : (x - 4 / 5) * (x ^ 2 + 4 / 5 * x + 16 / 25) = x ^ 3 - 64 / 125 := by ring
    linarith [mul_pos h1 h2]
  have : 2 / (1 - x) ≤ 10 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  linarith

/-- **The register**: `p = 4/3 < √2`, `q_- = 4/3`, `q_+ = 3/2`, `K_0 = 7`, `D_0 = 25`,
`C_0 = 40`, `G = 320 = 2C_0/(1 − 1/q_-)`, `A = 10^5`, schedule `aS`. -/
def parS : PP.RegParams where
  p := 4 / 3
  qm := 4 / 3
  qp := 3 / 2
  K0 := 7
  D0 := 25
  C0 := 40
  G := 320
  A := 100000
  a := aS
  p_gt := by norm_num
  p_lt := by norm_num
  qm_gt := by norm_num
  a_pos := aS_pos
  lo_ratio := fun n => (aS_ratio n).1
  hi_ratio := fun n => (aS_ratio n).2
  K0_ge := by norm_num [PP.sCells]
  D0_gt := by norm_num
  C0_eq := by norm_num [PP.sCells]
  G_ge := by norm_num
  A_cond := by
    have := Cp_four_thirds
    rw [div_le_iff₀ (by norm_num)]
    linarith
  A_gt := by norm_num

/-! ## The constants -/

/-- `K_sh := Ksh χ` (the three-resolvent constant of the cutoff; `> 4`). -/
def KshS : ℝ := PZ.Ksh Cutoff.witness

theorem four_lt_KshS : 4 < KshS := PZ.four_lt_Ksh _

theorem KshS_pos : 0 < KshS := by linarith [four_lt_KshS]

/-- Counting constants without `C_res` (for `θ_0(K)` and `CresOf`, which do not read it). -/
def KbS : Count.Consts := ⟨3, 370, 27, KshS, 0⟩

/-- `θ = min(10^{−12}, 1/(1024 K_sh K_e C_ph^3))`. -/
def θS : ℝ := min RunInst.θ0 (Count.theta0 KbS)

theorem θS_pos : 0 < θS := by
  unfold θS Count.theta0 KbS
  refine lt_min RunInst.θ0_pos ?_
  have := KshS_pos
  positivity

theorem θS_le : θS ≤ RunInst.θ0 := min_le_left _ _

theorem θS_lt_one : θS < 1 := θS_le.trans_lt RunInst.θ0_lt

/-- `C_res = max(CresOf K θ, C_lo/16)` ((6.45) and (C-lo)). -/
def CresS : ℝ :=
  max (Count.CresOf KbS θS) (AHMultiplier.cost (AHMultiplier.residualBump Cutoff.witness) / 16)

def KS : Count.Consts := ⟨3, 370, 27, KshS, CresS⟩

def CrefS : ℝ := 3 + Count.cplus KS θS + CresS * Count.sig5 θS

/-- `C_invt = Cinvt(K.crowd 2)` (`cfac = 2` with crowding). -/
def CinvtS : ℝ := Count.Cinvt (KS.crowd 2)

theorem CinvtS_ge : 15 ≤ CinvtS := le_max_left _ _

theorem CresS_ge_two : 2 ≤ CresS := by
  refine le_trans ?_ (le_max_left _ _)
  have hθ : 0 ≤ θS := θS_pos.le
  have hX : 0 ≤ Count.Xi θS := tsum_nonneg fun _ => by positivity
  have hKs := KshS_pos.le
  have hY : 0 ≤ Count.Yc KbS θS := by unfold Count.Yc KbS; positivity
  have hc : 0 ≤ Count.cplus KbS θS := tsum_nonneg fun _ => by unfold KbS; positivity
  have hprod : 0 ≤ 2 * Count.Yc KbS θS * (6 + 2 * Count.cplus KbS θS) := by positivity
  unfold Count.CresOf
  linarith

theorem CrefS_nonneg : 0 ≤ CrefS := by
  have hθ : 0 ≤ θS := θS_pos.le
  have hc : 0 ≤ Count.cplus KS θS := tsum_nonneg fun _ => by unfold KS; positivity
  have hs : 0 ≤ Count.sig5 θS := tsum_nonneg fun _ => by positivity
  have := CresS_ge_two
  unfold CrefS; positivity

/-! ## The shell floor `a′` with `k_c = 1`, `β = 15/16` -/

/-- `a′_0 = a_pre = 12`, `a′_k = ⌊(15/16) a_k⌋` for `k ≥ 1`. -/
def ashS (k : ℕ) : ℕ := if k = 0 then aS 0 else ⌊(15 / 16 : ℝ) * aS k⌋₊

/-- `(7/8) a ≤ ⌊(15/16) a⌋` for `a ≥ 16`. -/
theorem floor_ge (a : ℕ) (ha : 16 ≤ a) : (7 / 8 : ℝ) * a ≤ (⌊(15 / 16 : ℝ) * a⌋₊ : ℝ) := by
  have h1 := Nat.lt_floor_add_one ((15 / 16 : ℝ) * a)
  have h2 : (16 : ℝ) ≤ a := by exact_mod_cast ha
  linarith

theorem ashS_ge (k : ℕ) : (7 / 8 : ℝ) * aS k ≤ ashS k := by
  unfold ashS
  split_ifs with h
  · have : (0 : ℝ) ≤ aS k := Nat.cast_nonneg _
    subst h; linarith
  · exact floor_ge _ (aS_ge k (Nat.one_le_iff_ne_zero.2 h))

theorem ashS_pow (k : ℕ) : (4 / 3 : ℝ) ^ k ≤ ashS k := by
  have h1 := ashS_ge k
  have h2 := aP_ge k
  have : (aS k : ℝ) = 4 * aP k := by unfold aS; push_cast; ring
  have h3 : (0 : ℝ) ≤ aP k := Nat.cast_nonneg _
  linarith

theorem one_le_ashS (k : ℕ) : 1 ≤ ashS k := by
  have h := ashS_pow k
  have : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  exact_mod_cast this.trans h

/-- `Σ log(e f_k)/f_k < ∞` for every `f ≥ (4/3)^k` (the proof of `NVP.aP_summable`). -/
theorem summable_of_ge (f : ℕ → ℕ) (hf : ∀ k, (4 / 3 : ℝ) ^ k ≤ f k) :
    Summable fun k : ℕ => Real.log (Real.exp 1 * (f k : ℝ)) / (f k : ℝ) := by
  have hf1 : ∀ k, (1 : ℝ) ≤ f k := fun k =>
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4 / 3)).trans (hf k)
  set q : ℝ := Real.sqrt (3 / 4) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := by
    rw [hq, Real.sqrt_lt' one_pos]; norm_num
  have hgeo : Summable fun n : ℕ => 4 * q ^ n :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left 4
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hgeo
  · have h1 := hf1 k
    have h2 : (1 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    exact div_nonneg (Real.log_nonneg (one_le_mul_of_one_le_of_one_le h2 h1)) (by linarith)
  · have h1 := hf1 k
    set x : ℝ := (f k : ℝ) with hx
    have hx0 : 0 < x := by linarith
    have hlog : Real.log (Real.exp 1 * x) ≤ 4 * Real.sqrt x := by
      have := Real.log_le_rpow_div (x := Real.exp 1 * x) (ε := 1/2) (by positivity) (by norm_num)
      rw [← Real.sqrt_eq_rpow] at this
      have he : Real.exp 1 ≤ 3 := by
        have := Real.exp_one_lt_d9; linarith
      have hs : Real.sqrt (Real.exp 1 * x) ≤ 2 * Real.sqrt x := by
        rw [show (2:ℝ) = Real.sqrt 4 by
          rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)],
          ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) hx0.le)
      linarith
    have hqn : q ^ k * Real.sqrt x ≥ 1 := by
      have : Real.sqrt ((3/4:ℝ)^k * x) ≥ 1 := by
        rw [ge_iff_le, Real.one_le_sqrt]
        have := hf k
        have h34 : ((3/4:ℝ))^k * (4/3)^k = 1 := by rw [← mul_pow]; norm_num
        calc (1:ℝ) = (3/4)^k * (4/3)^k := h34.symm
          _ ≤ (3/4)^k * x := by gcongr
      rw [Real.sqrt_mul (by positivity)] at this
      have e : Real.sqrt ((3/4:ℝ)^k) = q ^ k := by
        rw [hq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
          Real.mul_self_sqrt (by norm_num)]
      rw [e] at this
      exact this
    rw [div_le_iff₀ hx0]
    have hsx := Real.sq_sqrt hx0.le
    calc Real.log (Real.exp 1 * x) ≤ 4 * Real.sqrt x := hlog
      _ ≤ 4 * Real.sqrt x * (q ^ k * Real.sqrt x) :=
          le_mul_of_one_le_right (by positivity) hqn
      _ = 4 * q ^ k * (Real.sqrt x ^ 2) := by ring
      _ = 4 * q ^ k * x := by rw [hsx]

theorem ashS_summable :
    Summable fun k : ℕ => Real.log (Real.exp 1 * (ashS k : ℝ)) / (ashS k : ℝ) :=
  summable_of_ge ashS ashS_pow

theorem ashS_term_nonneg (k : ℕ) : 0 ≤ Real.log (Real.exp 1 * (ashS k : ℝ)) / (ashS k : ℝ) := by
  have h1 : (1 : ℝ) ≤ ashS k := by exact_mod_cast one_le_ashS k
  have h2 : (1 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  exact div_nonneg (Real.log_nonneg (one_le_mul_of_one_le_of_one_le h2 h1)) (by linarith)

/-- `Λᶜ = Σ_k log(e a′_k)/a′_k`. -/
def ΛS : ℝ := Count.Lam ashS

theorem ΛS_nonneg : 0 ≤ ΛS := tsum_nonneg ashS_term_nonneg

/-- `δ_aux = θ exp(−C_invt Λᶜ)`, so `D_* δ_aux = θ` ((C-aux) with equality). -/
def δS : ℝ := θS * Real.exp (-(CinvtS * ΛS))

theorem δS_pos : 0 < δS := by unfold δS; have := θS_pos; positivity

theorem δS_le_θS : δS ≤ θS := by
  unfold δS
  have h : Real.exp (-(CinvtS * ΛS)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hC : 0 ≤ CinvtS := by linarith [CinvtS_ge]
    linarith [mul_nonneg hC ΛS_nonneg]
  have := θS_pos
  calc θS * _ ≤ θS * 1 := by gcongr
    _ = θS := mul_one _

theorem δS_lt_one : δS < 1 := δS_le_θS.trans_lt θS_lt_one

theorem exp_δS : Real.exp (CinvtS * ΛS) * δS = θS := by
  unfold δS
  rw [mul_left_comm, ← Real.exp_add]; simp

/-! ## The family `PS ε` -/

/-- **The parameter family**: `s = 3`, `a = aS`, `C_ph = 370`, `χ = Cutoff.witness`,
`K_sh = Ksh χ`, `C_res`, `C_ref`, `C_invt` as above, `κ = 1/4`, `B = 64`, `β = 15/16`,
`k_c = 1`, `δ_aux = δS`, `rq = 1` (the rule's window is `RT.withRq` of it), free `ε`. -/
def PS (ε : ℝ) : Params where
  s := 3
  a := aS
  Cph := 370
  χ := Cutoff.witness
  Ksh := KshS
  Cres := CresS
  Cref := CrefS
  Cinvt := CinvtS
  κ := 1 / 4
  B := 64
  ε := ε
  β := 15 / 16
  kc := 1
  δaux := δS

theorem PS_kc (ε : ℝ) : (PS ε).kc = 1 := rfl

theorem PS_kc_ne_top (ε : ℝ) : (PS ε).kc ≠ ⊤ := by
  rw [PS_kc]; exact ENat.one_ne_top

theorem PS_ashell (ε : ℝ) (k : ℕ) : (PS ε).ashell k = ashS k := by
  unfold Params.ashell ashS
  rcases k with _ | k
  · have h : ¬ ((PS ε).kc ≤ ((0 : ℕ) : ℕ∞)) := by rw [PS_kc]; simp
    simp only [h, ↓reduceIte]
    rfl
  · have h : (PS ε).kc ≤ ((k + 1 : ℕ) : ℕ∞) := by
      rw [PS_kc]; exact_mod_cast Nat.succ_pos k
    simp only [h, ↓reduceIte, Nat.succ_ne_zero]
    rfl

theorem PS_Λ (ε : ℝ) : (PS ε).Λ = ΛS := by
  rw [Params.Λ_eq_Lam]; unfold ΛS; congr 1; funext k; exact PS_ashell ε k

theorem PS_valid {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : (PS ε).Valid where
  three_le_s := le_rfl
  one_le_a0 := by show 1 ≤ aS 0; rw [aS_zero]; norm_num
  a_mono := aS_strictMono
  a_step := fun k => by
    rw [PS_ashell]
    show aS (k + 1) ≤ aS k + ashS k
    rcases k with _ | k
    · rw [aS_one]; simp [ashS, aS_zero]
    · have h2 := (aS_ratio (k + 1)).2
      have h3 := ashS_ge (k + 1)
      have h4 : ((aS (k + 1 + 1) : ℕ) : ℝ) ≤ aS (k + 1) + ashS (k + 1) := by
        have : (0 : ℝ) ≤ aS (k + 1) := Nat.cast_nonneg _
        linarith
      exact_mod_cast h4
  β_pos := by show (0 : ℝ) < 15 / 16; norm_num
  β_lt_one := by show (15 / 16 : ℝ) < 1; norm_num
  δaux_pos := δS_pos
  δaux_le_one := δS_lt_one.le
  Cph := by show (3 : ℝ) ≤ 370; norm_num
  Ksh := by show (1 : ℝ) ≤ KshS; linarith [four_lt_KshS]
  Cres := CresS_ge_two
  Cref := CrefS_nonneg
  κ_pos := by show (0 : ℝ) < 1 / 4; norm_num
  one_lt_B := by show (1 : ℝ) < 64; norm_num
  ε_pos := h0
  ε_lt_one := h1

theorem PS_sched (ε : ℝ) : Sched (PS ε) parS := ⟨rfl, fun _ => rfl⟩

theorem PS_compat (ε : ℝ) : (PS ε).Compat KS := by
  refine ⟨rfl, by show ((370 : ℕ) : ℝ) = 370; norm_num, rfl, rfl, ?_, ?_⟩
  · show ((27 : ℕ) : ℝ) = 3 * ((3 : ℕ) : ℝ) ^ 2; norm_num
  · rw [Params.cfac_of_ne_top _ (PS_kc_ne_top ε)]
    exact le_rfl

theorem PS_qstar {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (hδ : ε ≤ δS) : (PS ε).qstar ≤ θS := by
  have hΓ : (PS ε).Γ ≤ ε := by
    show ε ^ ((64 : ℝ) - 1) ≤ ε
    calc ε ^ ((64 : ℝ) - 1) ≤ ε ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge h0 h1.le (by norm_num)
      _ = ε := Real.rpow_one _
  unfold Params.qstar
  rw [PS_Λ]
  show Real.exp (CinvtS * ΛS) * (PS ε).Γ ≤ θS
  calc Real.exp (CinvtS * ΛS) * (PS ε).Γ ≤ Real.exp (CinvtS * ΛS) * δS :=
        mul_le_mul_of_nonneg_left (hΓ.trans hδ) (Real.exp_pos _).le
    _ = θS := exp_δS

theorem PS_small {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (hδ : ε ≤ δS) : (PS ε).Small θS := by
  have hc := PS_compat ε
  have hK : KS.Ok := by
    refine ⟨by simp [KS], by simp [KS], by simp [KS], ?_, ?_⟩
    · show (1 : ℝ) ≤ KshS; linarith [four_lt_KshS]
    · show (1 : ℝ) ≤ CresS; linarith [CresS_ge_two]
  have hth : θS ≤ Count.theta0 KS := min_le_right _ _
  have hres : Count.Yc KS θS * Count.sig5 θS ≤ 1 / 2 :=
    Count.cres_of_le_theta0 KS hK θS_pos.le hth
  have hCres : Count.CresOf KS θS ≤ CresS := le_max_left _ _
  have hcl := Count.closing_of_ge KS KshS_pos.le θS_pos.le hres hCres
  refine ⟨θS_pos, θS_le.trans (by unfold RunInst.θ0; norm_num), ?_, ?_, ?_, PS_qstar h0 h1 hδ,
    fun _ => ?_, fun _ => ?_⟩
  · rw [Params.Y_eq _ KS hc, Params.cplus_eq _ KS hc]
    exact hcl
  · rw [Params.cplus_eq _ KS hc, Params.σ5_eq_sig5]
    exact le_rfl
  · have : (fun k => Real.log (Real.exp 1 * (PS ε).ashell k) / (PS ε).ashell k) =
        fun k => Real.log (Real.exp 1 * (ashS k : ℝ)) / (ashS k : ℝ) := by
      funext k; rw [PS_ashell]
    rw [this]; exact ashS_summable
  · rw [PS_Λ]; exact exp_δS.le
  · have := le_max_right (Count.CresOf KbS θS)
      (AHMultiplier.cost (AHMultiplier.residualBump Cutoff.witness) / 16)
    show AHMultiplier.cost (AHMultiplier.residualBump Cutoff.witness) ≤ 16 * CresS
    unfold CresS; linarith

theorem PS_ccrowd {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (hδ : ε ≤ δS) : PZ.CCrowd (PS ε) := by
  refine ⟨?_, hδ, ?_⟩
  · show 3 + 3 * (1 / 4 : ℝ) ≤ ((64 : ℝ) - 1) * (1 - 15 / 16); norm_num
  · have hε : ε ≤ 1 / 2 := hδ.trans (δS_le_θS.trans (θS_le.trans (by unfold RunInst.θ0; norm_num)))
    have hsq : ε ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hε hε h0.le (by norm_num)
    show 2 * ε ^ 2 ≤ 1; linarith

theorem PS_Ksh (ε : ℝ) : PZ.Ksh (PS ε).χ ≤ (PS ε).Ksh := le_rfl

/-- The `C_ph` hypothesis of `RP.ruleRunS_isLong_iff` at `β′ = 7/8`: `2588/7 ≤ 370`. -/
theorem PS_cph (ε : ℝ) :
    4 / 3 * ((PP.sCells : ℝ) + parS.G / (parS.qm * (7 / 8))) ≤ (PS ε).Cph := by
  show 4 / 3 * ((PP.sCells : ℝ) + 320 / (4 / 3 * (7 / 8))) ≤ 370
  norm_num [PP.sCells]

/-- The `hβa` hypothesis of `RP.ruleRunS_isLong_iff` at `β′ = 7/8`: `β′ a_j ≤ a′_j`, `j ≥ 1`. -/
theorem PS_beta (ε : ℝ) (j : ℕ) : (7 / 8 : ℝ) * parS.a (j + 1) ≤ ((PS ε).ashell (j + 1) : ℝ) := by
  rw [PS_ashell]; exact ashS_ge (j + 1)

/-! ## The prefix numbers and (C-pre′) -/

/-- The prefix numbers at `ε`: `κ_pre = 1/4`, `τ_0 = 1/2`. -/
def nS (ε : ℝ) : Numerics := { Numerics.witness with ε := ε, κpre := 1 / 4, τ0 := 1 / 2 }

/-- `t = 1/(32 G^{16})`, `G = growth 1`; (C-pre′) holds for `ε ≤ t^4`. -/
def tS : ℝ := 1 / (32 * growth 1 ^ 16)

theorem tS_pos : 0 < tS := by unfold tS; have := growth_one_ge; positivity

theorem tS_le : tS ≤ 1 / 32 := by
  unfold tS
  have h : 1 ≤ growth 1 ^ 16 := one_le_pow₀ growth_one_ge
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

def εpre : ℝ := tS ^ 4

theorem εpre_pos : 0 < εpre := by unfold εpre; have := tS_pos; positivity

/-- (C-pre′) of `SB.Hyp` at `a_0 = 16`: `8 G^{16} ε ≤ (1/2) ε^{1/4}` for `0 < ε ≤ t^4`. -/
theorem PS_cpre {ε : ℝ} (h0 : 0 < ε) (hp : ε ≤ εpre) :
    8 * growth 1 ^ (PS ε).a 1 * (PS ε).ε ≤ δstar (nS ε) := by
  show 8 * growth 1 ^ aS 1 * ε ≤ (1 / 2) * ε ^ (1 / 4 : ℝ)
  rw [aS_one]
  set u : ℝ := ε ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos h0 _
  have hε : ε = u ^ 4 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
  have ht := tS_pos
  have hut : u ≤ tS := by
    have h4 : εpre ^ (1 / 4 : ℝ) = tS := by
      unfold εpre
      rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast ht.le (by norm_num)
    rw [hu, ← h4]
    exact Real.rpow_le_rpow h0.le hp (by norm_num)
  have hG : growth 1 ^ 16 * tS = 1 / 32 := by
    unfold tS
    have : 0 < growth 1 ^ 16 := by have := growth_one_ge; positivity
    calc growth 1 ^ 16 * (1 / (32 * growth 1 ^ 16)) = (growth 1 ^ 16 / growth 1 ^ 16) / 32 := by
          ring
      _ = 1 / 32 := by rw [div_self this.ne']
  have hG0 : 0 ≤ growth 1 ^ 16 := by have := growth_one_ge; positivity
  have hu1 : u ≤ 1 := hut.trans (tS_le.trans (by norm_num))
  rw [hε]
  calc 8 * growth 1 ^ 16 * u ^ 4 = 8 * growth 1 ^ 16 * u * u ^ 3 := by ring
    _ ≤ 8 * growth 1 ^ 16 * tS * u ^ 3 := by gcongr
    _ = u ^ 3 / 4 := by rw [mul_assoc 8, hG]; ring
    _ ≤ 1 / 2 * u := by
      have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu0.le hu1
      have : u ^ 3 ≤ u := by
        calc u ^ 3 = u * u ^ 2 := by ring
          _ ≤ u * 1 := mul_le_mul_of_nonneg_left hu2 hu0.le
          _ = u := mul_one u
      linarith

/-! ## The legal family and the legal parameter set -/

/-- **All the parameter hypotheses hold together** on the family, `0 < ε ≤ δ_aux`, `ε ≤ t^4`,
every unit-box sample: `SB.Hyp`, `Valid`, `Small θS`, `Compat KS`, `Sched`; the `C_ph` and `β′`
hypotheses of `RP.ruleRunS_isLong_iff` at `β′ = 7/8`; `Ksh χ ≤ K_sh`; `k_c = 1`; `CCrowd`. -/
theorem legal_family {ε : ℝ} (h0 : 0 < ε) (hδ : ε ≤ δS) (hp : ε ≤ εpre) (ω : Disorder)
    (hω : AJGood.UnitBox ω) :
    Hyp (PS ε) parS (nS ε) 1 ω ∧ (PS ε).Valid ∧ (PS ε).Small θS ∧ (PS ε).Compat KS ∧
      Sched (PS ε) parS ∧
      4 / 3 * ((PP.sCells : ℝ) + parS.G / (parS.qm * (7 / 8))) ≤ (PS ε).Cph ∧
      (∀ j, (7 / 8 : ℝ) * parS.a (j + 1) ≤ ((PS ε).ashell (j + 1) : ℝ)) ∧
      PZ.Ksh (PS ε).χ ≤ (PS ε).Ksh ∧ (PS ε).kc = 1 ∧ PZ.CCrowd (PS ε) := by
  have h1 : ε < 1 := lt_of_le_of_lt hδ δS_lt_one
  have hv := PS_valid h0 h1
  refine ⟨⟨hv, PS_sched _, rfl, by norm_num [nS], by norm_num [nS], by norm_num [nS], ?_, hω,
    zero_le_one, SB.witness_profile, PS_cpre h0 hp⟩, hv, PS_small h0 h1 hδ, PS_compat _,
    PS_sched _, PS_cph _, PS_beta _, PS_Ksh _, PS_kc _, PS_ccrowd h0 h1 hδ⟩
  show 0 ≤ CinvtS
  linarith [CinvtS_ge]

/-- `ε_S = min(δ_aux, t^4)`. -/
def εS : ℝ := min δS εpre

theorem εS_pos : 0 < εS := lt_min δS_pos εpre_pos

/-- **The parameter set** `PSJ = PS εS`, prefix numbers `nSJ = nS εS`. -/
def PSJ : Params := PS εS

def nSJ : Numerics := nS εS

/-- **The joined hypotheses at one parameter set**, for every unit-box sample. -/
theorem legal_params (ω : Disorder) (hω : AJGood.UnitBox ω) :
    Hyp PSJ parS nSJ 1 ω ∧ PSJ.Valid ∧ PSJ.Small θS ∧ PSJ.Compat KS ∧ Sched PSJ parS ∧
      4 / 3 * ((PP.sCells : ℝ) + parS.G / (parS.qm * (7 / 8))) ≤ PSJ.Cph ∧
      (∀ j, (7 / 8 : ℝ) * parS.a (j + 1) ≤ (PSJ.ashell (j + 1) : ℝ)) ∧
      PZ.Ksh PSJ.χ ≤ PSJ.Ksh ∧ PSJ.kc = 1 ∧ PZ.CCrowd PSJ :=
  legal_family εS_pos (min_le_left _ _) (min_le_right _ _) ω hω

end PX.SL
