import imbrie.QXFinal
import imbrie.QPCI
import imbrie.QPConstExCut
import imbrie.QPConstExGeom
import imbrie.QPConstExRule

/-! # QPConstExCI · package CONST2: the constant conditions of CI2 at FIN's family

Round QA, package **CONST2** (follow-up of CONST after CI2), log `QP_CONST2_log.md`.

CI2 (`QPCI.lean`) asks, besides its open fields `Inter`, `HermPhys`, `Scene`, two constant
structures: `QPCI.EpsCI F γ c` (CP2-I §9 (27)–(29) in the repository convention, CI1's rate
conditions) and `QPCI.DimC M F` (CP2 (D)), with `c : QPCI.CIPar = (μ, ν, S, C_rem, Γ̄, K_strip, B, q₋)`.
Here they are proved at FIN's family `QXFinal.FX ρ_0 ε_x` for every `ε_x ≤ εCI S C_rem`.

**The parameters** (`cT S Crem ε`), the values CI2's open fields are stated with (CP2-I standing
parameters, `QP_CI2_log.md` §2):

* `Γ̄ = C_norm Γ`, `Γ = ε^{B−1}` (`= (PT ε).Γ`), `C_norm = max(4D_*, D_*^4, 2)`, `D_* = e^{C_invt Λᶜ}`
  (CP2-I: `C_norm ≥ max(4D_*, D_*^4, 2)`; Lean's `q_* = D_*Γ`, `Params.qstar`);
* `μ = μ_cmp = log(1/Γ̄)/(4C_ph)`, `C_ph = 183` (CP2-I's comparison rate; it grows like
  `log(1/ε)`, so `c` depends on `ε`: CP2 (28) second / CI2's `e28b` forces `ν ≳ log(1/ε)`);
* `S`: the interaction budget of `Inter` (`Σ a_i ≤ S`), a **parameter** `S ≥ 0` (CP2 (7): `S ≤ 1`;
  the repository-convention value is CI2a's open work); `ν = μ − 2S` (CI1);
* `C_rem`: the tail constant of `Scene` (`η = C_rem|J|Γ̄^b`), a **parameter** `C_rem ≥ 0`;
  `CremP` is CP2 (21)'s value (summable, `CremP_summable`);
* `K_strip = 300` (CP2 (28) second, paper form: `(B−1)K_strip/(64C_ph) ≥ κ_B + 4` needs
  `K_strip ≥ 291`; the repository form needs only `≥ 81` with the cut below), `B = 162`, `q₋ = 17/10`.

**The cut** `εCI S C_rem = min(e^{−10(2S+1)}, 1/C_norm, 1/X_29)`, `X_29 = 4(C_rem C_cmp + 128e^{4S}(K_strip+1))`.

* `epsCI_X`, `dimC_X` prove `EpsCI` and `DimC` at FIN's family `FX ρ_0 ε_x`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal

namespace QPConstExCI

open QPConstEx QXFinal

/-! ## The parameters -/

/-- `D_* = e^{C_invt Λᶜ}` (Lean's `q_* = D_* Γ`). -/
def DsT : ℝ := Real.exp (CinvtT * ΛT)

theorem one_le_DsT : 1 ≤ DsT := one_le_DT

/-- `C_norm = max(4D_*, D_*^4, 2)` (CP2-I standing parameters). -/
def CnormT : ℝ := max (max (4 * DsT) (DsT ^ 4)) 2

theorem CnormT_ge : 2 ≤ CnormT := le_max_right _ _

theorem CnormT_pos : 0 < CnormT := by linarith [CnormT_ge]

theorem CnormT_ge_D : 4 * DsT ≤ CnormT ∧ DsT ^ 4 ≤ CnormT :=
  ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _)⟩

/-- `Γ̄ = C_norm Γ = C_norm ε^{B−1}`. -/
def GbarT (ε : ℝ) : ℝ := CnormT * ε ^ ((162 : ℝ) - 1)

/-- `μ_cmp = log(1/Γ̄)/(4C_ph)`, `C_ph = 183`. -/
def μT (ε : ℝ) : ℝ := Real.log (1 / GbarT ε) / (4 * 183)

/-- `K_strip = 300`. -/
def KsT : ℕ := 300

/-- **The comparison constants** at `ε`: `μ = μ_cmp`, `ν = μ − 2S`, `S`, `C_rem`, `Γ̄ = C_norm ε^{161}`,
`K_strip = 300`, `B = 162`, `q₋ = 17/10`. -/
def cT (S Crem ε : ℝ) : QPCI.CIPar := ⟨μT ε, μT ε - 2 * S, S, Crem, GbarT ε, KsT, 162, 17 / 10⟩

/-- CP2 (18): `C_phys = max(C_ph, C_org/q₊)`. -/
def CphysT : ℝ := max 183 (parT.Corg / parT.qp)

/-- The summand of CP2 (21) at grade `p + 1`. -/
def remTerm (p : ℕ) : ℝ :=
  (1 + 2 * CphysT * ((p : ℝ) + 1)) * (1 + CresT * ((p : ℝ) + 2) ^ 5) * (1 / 4) ^ (p + 1)

/-- **CP2 (21)**: `C_rem = Σ_{p≥1} (1 + 2C_phys p)[1 + C_res(1+p)^5]4^{−p}`. -/
def CremP : ℝ := ∑' p : ℕ, remTerm p

theorem CphysT_pos : 0 < CphysT := lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem remTerm_nonneg (p : ℕ) : 0 ≤ remTerm p := by
  have := CphysT_pos; have := CresT_ge_two
  unfold remTerm; positivity

theorem CremP_nonneg : 0 ≤ CremP := tsum_nonneg remTerm_nonneg

/-- CP2 (21) is a convergent series (so `CremP` is its value, not the junk `0`). -/
theorem CremP_summable : Summable remTerm := by
  have hg : Summable fun n : ℕ => ((n : ℝ) ^ 6 * (1 / 4 : ℝ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 6 (by norm_num)
  have hg2 := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ 6 * (1 / 4 : ℝ) ^ n) 2).2 hg
  have hC := CphysT_pos; have hR := CresT_ge_two
  refine Summable.of_nonneg_of_le remTerm_nonneg (fun p => ?_)
    (hg2.mul_left (4 * ((1 + 2 * CphysT) * (1 + CresT))))
  have hp : (1 : ℝ) ≤ (p : ℝ) + 2 := by have : (0 : ℝ) ≤ p := Nat.cast_nonneg p; linarith
  have h1 : 1 + 2 * CphysT * ((p : ℝ) + 1) ≤ (1 + 2 * CphysT) * ((p : ℝ) + 2) := by
    rw [add_mul, one_mul]
    linarith [mul_le_mul_of_nonneg_left (show (p : ℝ) + 1 ≤ (p : ℝ) + 2 by linarith)
      (by linarith : (0 : ℝ) ≤ 2 * CphysT)]
  have h2 : 1 + CresT * ((p : ℝ) + 2) ^ 5 ≤ (1 + CresT) * ((p : ℝ) + 2) ^ 5 := by
    rw [add_mul, one_mul]
    linarith [one_le_pow₀ (n := 5) hp]
  have hq : (1 / 4 : ℝ) ^ (p + 1) = 4 * (1 / 4 : ℝ) ^ (p + 2) := by ring
  unfold remTerm
  rw [hq]
  push_cast
  have h4 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (p + 2) := by positivity
  calc (1 + 2 * CphysT * ((p : ℝ) + 1)) * (1 + CresT * ((p : ℝ) + 2) ^ 5) *
        (4 * (1 / 4 : ℝ) ^ (p + 2))
      ≤ ((1 + 2 * CphysT) * ((p : ℝ) + 2)) * ((1 + CresT) * ((p : ℝ) + 2) ^ 5) *
        (4 * (1 / 4 : ℝ) ^ (p + 2)) := by
        gcongr
    _ = 4 * ((1 + 2 * CphysT) * (1 + CresT)) * (((p : ℝ) + 2) ^ 6 * (1 / 4 : ℝ) ^ (p + 2)) := by
        ring

/-! ## The cut -/

/-- `e^{−10(2S+1)}`: makes `ν = μ_cmp − 2S ≥ 1` and the repository form of (28) second. -/
def eL (S : ℝ) : ℝ := Real.exp (-(10 * (2 * S + 1)))

/-- `X_29 = 4 C_err`, `C_err = C_rem C_cmp + 128e^{4S}(K_strip+1)` (CI2's (29)). -/
def X29 (S Crem : ℝ) : ℝ := 4 * (Crem * (CcmpT : ℝ) + 128 * Real.exp (4 * S) * ((KsT : ℝ) + 1))

/-- **The CI cut** `εCI = min(e^{−10(2S+1)}, 1/C_norm, 1/X_29)`. -/
def εCI (S Crem : ℝ) : ℝ := min (min (eL S) (1 / CnormT)) (1 / X29 S Crem)

theorem X29_pos {S Crem : ℝ} (hC : 0 ≤ Crem) : 0 < X29 S Crem := by
  unfold X29; positivity

theorem εCI_pos {S Crem : ℝ} (hC : 0 ≤ Crem) : 0 < εCI S Crem := by
  have := X29_pos (S := S) hC
  have := CnormT_pos
  unfold εCI eL
  refine lt_min (lt_min (Real.exp_pos _) ?_) ?_ <;> positivity

/-- **The arithmetic of the cut**: for `0 < ε ≤ εCI S C_rem` (`S, C_rem ≥ 0`). -/
theorem cut_facts {S Crem ε : ℝ} (hS : 0 ≤ S) (hC : 0 ≤ Crem) (h0 : 0 < ε)
    (h : ε ≤ εCI S Crem) :
    ε ≤ Real.exp (-1) ∧ ε < 1 ∧ 0 ≤ GbarT ε ∧ GbarT ε ≤ ε ^ (((162 : ℝ) - 1) / 2) ∧
    1 ≤ μT ε - 2 * S ∧
    4 * (κBT + 4) * Real.log (1 / ε) ≤ (μT ε - 2 * S) * (KsT : ℝ) ∧
    X29 S Crem * ε ^ (4 : ℝ) ≤ 1 := by
  have hL : ε ≤ eL S := h.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hN : ε ≤ 1 / CnormT := h.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hX : ε ≤ 1 / X29 S Crem := h.trans (min_le_right _ _)
  have hCn := CnormT_pos
  have hXp := X29_pos (S := S) hC
  -- `l = log ε ≤ −10(2S+1)`
  have hl : Real.log ε ≤ -(10 * (2 * S + 1)) := by
    have := Real.log_le_log h0 hL
    rwa [eL, Real.log_exp] at this
  have he1 : ε ≤ Real.exp (-1) :=
    hL.trans (Real.exp_le_exp.2 (by linarith))
  have hlt1 : ε < 1 := he1.trans_lt
    ((Real.exp_lt_exp.2 (by norm_num : (-1 : ℝ) < 0)).trans_eq Real.exp_zero)
  -- `C_norm ε ≤ 1`
  have hCe : CnormT * ε ≤ 1 := by
    rw [le_div_iff₀ hCn] at hN; linarith
  have hlogC : Real.log CnormT ≤ -Real.log ε := by
    have h1 : CnormT ≤ 1 / ε := by rw [le_div_iff₀ h0]; exact hCe
    have := Real.log_le_log hCn h1
    rwa [one_div, Real.log_inv] at this
  have hp161 : (0 : ℝ) < ε ^ ((162 : ℝ) - 1) := Real.rpow_pos_of_pos h0 _
  have hG0 : 0 < GbarT ε := mul_pos hCn hp161
  -- `log Γ̄ = log C_norm + 161 log ε`
  have hlogG : Real.log (GbarT ε) = Real.log CnormT + 161 * Real.log ε := by
    unfold GbarT
    rw [Real.log_mul hCn.ne' hp161.ne', Real.log_rpow h0]
    norm_num
  have hμ : μT ε = -(Real.log CnormT + 161 * Real.log ε) / (4 * 183) := by
    unfold μT
    rw [one_div, Real.log_inv, hlogG]
  have hμge : -(160 * Real.log ε) / (4 * 183) ≤ μT ε := by
    rw [hμ]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith
  have hlog1 : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
  refine ⟨he1, hlt1, hG0.le, ?_, ?_, ?_, ?_⟩
  · -- `C_norm ε^{161} ≤ ε^{160} ≤ ε^{80.5}`
    have e1 : ε ^ ((162 : ℝ) - 1) = ε ^ (160 : ℝ) * ε := by
      rw [show (162 : ℝ) - 1 = 160 + 1 by norm_num, Real.rpow_add_one h0.ne']
    have hp160 : (0 : ℝ) ≤ ε ^ (160 : ℝ) := (Real.rpow_pos_of_pos h0 _).le
    have h2 : GbarT ε ≤ ε ^ (160 : ℝ) := by
      unfold GbarT
      rw [e1]
      calc CnormT * (ε ^ (160 : ℝ) * ε) = (CnormT * ε) * ε ^ (160 : ℝ) := by ring
        _ ≤ 1 * ε ^ (160 : ℝ) := by gcongr
        _ = ε ^ (160 : ℝ) := one_mul _
    exact h2.trans (Real.rpow_le_rpow_of_exponent_ge h0 hlt1.le (by norm_num))
  · linarith
  · rw [hlog1]
    unfold KsT
    norm_num [κBT, κT]
    linarith
  · have h4 : ε ^ (4 : ℝ) ≤ ε := by
      calc ε ^ (4 : ℝ) ≤ ε ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge h0 hlt1.le (by norm_num)
        _ = ε := Real.rpow_one _
    have hXe : X29 S Crem * ε ≤ 1 := by
      rw [le_div_iff₀ hXp] at hX; linarith
    calc X29 S Crem * ε ^ (4 : ℝ) ≤ X29 S Crem * ε := by gcongr
      _ ≤ 1 := hXe

/-! ## The conditions at the family -/

/-- **`EpsCI` at FIN's family** for every `ε_x ≤ εCI S C_rem`. -/
theorem epsCI_X (ρ0 : ℝ≥0) {S Crem εx γ : ℝ} (hS : 0 ≤ S) (hC : 0 ≤ Crem) (hx : 0 < εx)
    (hxc : εx ≤ εCI S Crem) (hγ : (FX ρ0 εx).InRange γ) :
    QPCI.EpsCI (FX ρ0 εx) γ (cT S Crem (epsOf γ)) := by
  have h0 : 0 < epsOf γ := epsOf_pos hγ.1
  have hlt : epsOf γ < εx := (eps_lt_x (FX_pos hx) hγ).trans_le (min_le_right _ _)
  obtain ⟨he1, hlt1, hG0, hGle, hν, h28, h29⟩ := cut_facts hS hC h0 (hlt.le.trans hxc)
  exact
    { nu_ge := hν
      room := by show 2 * S + (μT (epsOf γ) - 2 * S) ≤ μT (epsOf γ); linarith
      Ks_ge := by show 2 ≤ KsT; norm_num [KsT]
      Crem_nonneg := hC
      coup := by
        show |epsOf γ ^ (162 : ℝ)| ≤ 1
        rw [abs_of_nonneg (Real.rpow_nonneg h0.le _)]
        exact Real.rpow_le_one h0.le hlt1.le (by norm_num)
      eps_pos := h0
      eps_le := he1
      Gbar_nonneg := hG0
      Gbar_le := hGle
      B_ge := by show (1 : ℝ) ≤ 162; norm_num
      sched := fun j => (aT_ratio (j + 1)).1
      e28a := by show κBT + 4 ≤ ((162 : ℝ) - 1) * (17 / 10) / 2; norm_num [κBT, κT]
      e28b := h28
      e29 := h29 }

/-- **`DimC` at FIN's family** (CP2 (D)): `3(216 + 2·12145 + 2·210 + 2·12358/0.7 + 6) + 1 ≈ 180722.7
≤ 434935 = C_dim`. Holds for every cut. -/
theorem dimC_X (ρ0 : ℝ≥0) (εx : ℝ) : QPCI.DimC MT (FX ρ0 εx) where
  dim := by
    show 3 * ((216 : ℝ) + 2 * ((12145 : ℕ) : ℝ) + 2 * ((210 : ℕ) : ℝ) +
      2 * ((210 + 12145 + 3 : ℕ) : ℝ) / (17 / 10 - 1) + 6) + 1 ≤ 434935
    norm_num

/-- Non-vacuity: the paper instance's cut is positive (`ε_x = εCI 1 CremP`). -/
theorem εCI_paper_pos : 0 < εCI 1 CremP := εCI_pos CremP_nonneg

end QPConstExCI
