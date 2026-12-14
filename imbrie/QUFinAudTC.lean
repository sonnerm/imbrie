import imbrie.QPBXTermsCAsm
import imbrie.QPBXFlowOps
import imbrie.QPBXFlowBits
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QUCovTriv

/-! # QUFinAudTC · the frozen Type II pieces over `CLEx` leave no room for a capped shell

Round of 2026-12-07 19:00, item 4, worker QUFinAud (adversary of the final assembly). Log:
`QU_FINAUD_log.md`. Targets: the pieces frozen by TERMS-C in `QPBXTermsCAsm` (upstream `91a833a`) and
entering `QUFin.RemainingNow` through `QPBXTC.bx_F3_C`.

**Finding.** A shell row costs at most its window: `rowF δ x = (max |x| δ)⁻¹ ≤ δ⁻¹`, and the window of the
principal of every shell of the run is `≥ τ₀ ε^{κ n_h}` (`QUWt.window_F3`). So, if every row of every
surviving term is ERASED, STRUCT and WEIGHT bound each term by `symW · ubound` (`QPBXA.ubound`, the bound
`Spec.weight` uses without kept rows), FIBERSYM and COUNT bound `Σ symW` by `e^{C_bx n}`, and
`‖A_t‖ ≤ e^{C_bx n} ubound ≤ M_t` by the price smallness `e^{C_T2} ε^{1−ρ−κC_E} τ₀^{−V} ≤ 1` (which holds
on the range of `F3`, `r_F3`). A capped shell has `M_t < ‖A_t‖` (`QPT2Cover.tM_lt_of_cap_lt_one`).

* `noCap_of_frozen`: any rule `Y` over `CLEx`; at a capped shell where the full erasure fits the
  erased budget (`hbud`: all rows `≤ V n`, their grades `≤ C_E n`) and every row is bounded by its
  erased factor (`hwin`), STRUCT ∧ WEIGHT ∧ FIBERSYM ∧ COUNT and the smallness give `False`.
* `small_of_r`: the smallness at a shell from the constant condition; `r_F3`: the constant condition on
  the range of `F3` (from upstream's band `rII_band_FX`, as `QUCovFin.r_F2` at `F2`).
* `noCap_F3`: at `F3` with FLOW-D's constants, the fields `fiber` (without its KEPT conjunct), `ops_run`,
  `bits_run`, `lab_run` of `QUFin.RemainingNow` (with `hwin`, `hbud` at the shell) exclude the capped shell.
* `grade_lt_of_sel`, `grade_sel_lt_root_F3`: a record selected at an earlier step than a capped shell's root has
  a smaller grade (upstream's TERMS-C risk 2, the `cutY` grade guard, cannot bite at a capped shell).

Consequence (log §T1): where the frozen pieces hold, a capped shell can only sit where `hwin` or `hbud` fails
(a row above its erased factor, more than `⌊V n⌋` rows, or row grades above `C_E n`); everywhere else the
kept-row machinery (KEPT, ROWS-ALL, DR-SEL, PIV, the DR certificates) and `T2Loc` are never used
(`QUFinAudAsm.qaStatement_of_remainingNoCap`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPBXT

namespace QUFinAudTC

open QPBXTC QPBXTC.CLEx

variable {F : RuleFam} {γ : ℝ}

/-! ## 1. The generic statement -/

/-- **The frozen pieces exclude a capped shell whose terms can be fully erased.** -/
theorem noCap_of_frozen (Y : YRuleC F γ) (c : QPBX.Consts) {K Cw ρw : ℝ} (hK0 : 0 ≤ K)
    (hS : StructStmtC Y K) (hW : WeightStmtC Y K Cw ρw) (hFS : FiberSymStmtC Y)
    (hC : CountBC (toLExpC Y) c) (hCw : Cw ≤ c.Cbx) (hρ : ρw ≤ c.ρ)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1)
    (hκ : 0 ≤ (F.P γ).κ)
    {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    (hwin : ∀ τ ∈ ltsC (toLExpC Y) L ω j i t,
      QPBXY.rowsAll (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ) ≤
        QPBXY.eFac F γ (ersOfC F γ L ω (fun _ => false) τ))
    (hbud : ∀ τ ∈ ltsC (toLExpC Y) L ω j i t,
      (((ersOfC F γ L ω (fun _ => false) τ).sum : ℕ) : ℝ) ≤ c.CE * grade F γ ω L j i ∧
        ((ersOfC F γ L ω (fun _ => false) τ).length : ℝ) ≤ c.V * grade F γ ω L j i)
    (hsmall : 0 ≤ Weak.tM (F.Pr γ ω) (St F γ ω L j) i t →
      Real.exp (c.Cbx * grade F γ ω L j i) * QPBXA.ubound (F := F) (γ := γ) c L ω j i t ≤
        Weak.tM (F.Pr γ ω) (St F γ ω L j) i t) :
    ¬ CapFail F γ L ω j i t := by
  intro hf
  obtain ⟨hApos, hMA⟩ := tM_lt_of_cap_lt_one hf.2.2.2.1 hf.2.2.2.2.2
  set X := toLExpC Y with hX
  set n := grade F γ ω L j i with hn
  set M := Weak.tM (F.Pr γ ω) (St F γ ω L j) i t with hMdef
  set U := QPBXA.ubound (F := F) (γ := γ) c L ω j i t with hU
  set lts := ltsC X L ω j i t with hlts
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  -- `A_t` is the sum of the surviving terms
  have hA : Weak.A (F.Pr γ ω) (St F γ ω L j) i t = (lts.map lEvalC).sum := by
    rw [sumBC_yrule Y L ω j i t, hlts]
    exact (sum_filter_ne_zeroC L _).symm
  -- `M_t ≥ 0` (from WEIGHT at a surviving term; there is one since `A_t ≠ 0`)
  have hM0 : 0 ≤ M := by
    by_cases hl : lts = []
    · exfalso
      rw [hA, hl] at hApos
      simp at hApos
    · obtain ⟨τ, hτ⟩ := List.exists_mem_of_ne_nil lts hl
      have h3 := hW L ω j i t hf τ hτ
      have hwN := QPBXY.wN_nonneg hK0 (toL τ)
      have hsym := QPBXY.symW_pos (toL τ)
      by_contra hneg
      have hneg' : M < 0 := not_le.mp hneg
      have : QPBXY.symW (toL τ) * M * Real.exp (Cw * n) * (F.P γ).ε ^ ((n : ℝ) - ρw * n) < 0 := by
        have h1 := mul_neg_of_pos_of_neg hsym hneg'
        have h2 := mul_neg_of_neg_of_pos h1 (Real.exp_pos (Cw * n))
        exact mul_neg_of_neg_of_pos h2 (Real.rpow_pos_of_pos hε0 _)
      linarith
  -- every surviving term is at most `symW · ubound`
  have hper : ∀ τ ∈ lts, ‖lEvalC τ‖ ≤ QPBXY.symW (toL τ) * U := by
    intro τ hτ
    set eF := QPBXY.eFac F γ (ersOfC F γ L ω (fun _ => false) τ) with heFdef
    have heF : 0 ≤ eF := QPBXY.eFac_nonneg hε0 hτ0 _
    have h1 := hS L ω j i t hf τ hτ
    have h2 := hwin τ hτ
    have h3 := hW L ω j i t hf τ hτ
    have hwN := QPBXY.wN_nonneg hK0 (toL τ)
    have hsym := QPBXY.symW_pos (toL τ)
    have hub := QPBXA.perTerm_le_ubound (F := F) (γ := γ) c (L := L) (ω := ω) (j := j) (i := i)
      (t := t) hε0 hε1 hτ0 hτ1 hκ hM0 (ρw * n) (ersOfC F γ L ω (fun _ => false) τ)
      (mul_le_mul_of_nonneg_right hρ hn0) (hbud τ hτ).1 (hbud τ hτ).2
    have hexp' : Real.exp (Cw * n) ≤ Real.exp (c.Cbx * n) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCw hn0)
    have hεp : 0 ≤ (F.P γ).ε ^ ((n : ℝ) - ρw * n) := (Real.rpow_pos_of_pos hε0 _).le
    calc ‖lEvalC τ‖
        ≤ QPBXY.wN K (toL τ) * QPBXY.rowsAll (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ) := h1
      _ ≤ QPBXY.wN K (toL τ) * eF := mul_le_mul_of_nonneg_left h2 hwN
      _ ≤ (QPBXY.symW (toL τ) * M * Real.exp (Cw * n) * (F.P γ).ε ^ ((n : ℝ) - ρw * n)) * eF :=
          mul_le_mul_of_nonneg_right h3 heF
      _ = QPBXY.symW (toL τ) * (M * Real.exp (Cw * n) * (F.P γ).ε ^ ((n : ℝ) - ρw * n) * eF) := by
          ring
      _ ≤ QPBXY.symW (toL τ) * (M * Real.exp (c.Cbx * n) * (F.P γ).ε ^ ((n : ℝ) - ρw * n) * eF) := by
          refine mul_le_mul_of_nonneg_left ?_ hsym.le
          refine mul_le_mul_of_nonneg_right ?_ heF
          refine mul_le_mul_of_nonneg_right ?_ hεp
          exact mul_le_mul_of_nonneg_left hexp' hM0
      _ ≤ QPBXY.symW (toL τ) * U := mul_le_mul_of_nonneg_left hub hsym.le
  -- `U ≥ 0`
  have hU0 : 0 ≤ U := by
    have h1 := QPBXY.eFac_nonneg (F := F) (γ := γ) hε0 hτ0 (QPBXA.ersMax c n)
    have h2 : 0 ≤ (F.P γ).ε ^ ((n : ℝ) - c.ρ * n) := (Real.rpow_pos_of_pos hε0 _).le
    exact mul_nonneg (mul_nonneg (mul_nonneg hM0 (Real.exp_pos _).le) h2) h1
  -- `Σ symW ≤ #codes` (FIBERSYM on each fiber)
  have hsymsum : (lts.map fun τ => QPBXY.symW (toL τ)).sum ≤ ((codesC X L ω j i t).length : ℝ) := by
    have e : ((codesC X L ω j i t).map fun T =>
        ((lts.filter fun τ => decide (X.code L ω j i t τ = T)).map fun τ => QPBXY.symW (toL τ)).sum).sum =
          (lts.map fun τ => QPBXY.symW (toL τ)).sum :=
      QPBXA.sum_dedup_fiber (X.code L ω j i t) (fun τ => QPBXY.symW (toL τ)) lts
    rw [← e]
    calc ((codesC X L ω j i t).map fun T =>
          ((lts.filter fun τ => decide (X.code L ω j i t τ = T)).map fun τ => QPBXY.symW (toL τ)).sum).sum
        ≤ ((codesC X L ω j i t).map fun _ => (1 : ℝ)).sum :=
          List.sum_le_sum fun T hT => hFS L ω j i t hf T hT
      _ = ((codesC X L ω j i t).length : ℝ) := by simp
  -- the sum
  have hsum : ‖Weak.A (F.Pr γ ω) (St F γ ω L j) i t‖ ≤ Real.exp (c.Cbx * n) * U := by
    rw [hA]
    calc ‖(lts.map lEvalC).sum‖ ≤ (lts.map fun τ => ‖lEvalC τ‖).sum := by
          have := QPBXY.norm_list_sum_le (lts.map lEvalC)
          simpa [List.map_map, Function.comp_def] using this
      _ ≤ (lts.map fun τ => QPBXY.symW (toL τ) * U).sum := List.sum_le_sum fun τ hτ => hper τ hτ
      _ = (lts.map fun τ => QPBXY.symW (toL τ)).sum * U := by rw [List.sum_map_mul_right]
      _ ≤ ((codesC X L ω j i t).length : ℝ) * U := mul_le_mul_of_nonneg_right hsymsum hU0
      _ ≤ Real.exp (c.Cbx * n) * U := mul_le_mul_of_nonneg_right (hC L ω j i t hf) hU0
  have := hsmall hM0
  linarith

/-! ## 2. The smallness at a shell from the constant condition -/

/-- **The growth algebra** (plain reals): `e^{C n}(M e^{C n} ε^{n−ρn} Π_{h∈ers} τ⁻¹ε^{−κh}) ≤ M` when
`|ers| ≤ V n`, `Σ ers ≤ C_E n` and `e^{2C} ε^{1−ρ−κC_E} τ^{−V} ≤ 1` (`0 < ε, τ ≤ 1`, `κ, M ≥ 0`). -/
theorem small_core {M Cb ρ CE V κ ε τ : ℝ} {n : ℕ} {ers : List ℕ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hκ : 0 ≤ κ) (hM : 0 ≤ M)
    (hlen : (ers.length : ℝ) ≤ V * n) (hsum : ((ers.sum : ℕ) : ℝ) ≤ CE * n)
    (hr : Real.exp (2 * Cb) * ε ^ (1 - ρ - κ * CE) * τ ^ (-V) ≤ 1) :
    Real.exp (Cb * n) * (M * Real.exp (Cb * n) * ε ^ ((n : ℝ) - ρ * n) *
      (ers.map fun h : ℕ => τ⁻¹ * ε ^ (-(κ * (h : ℝ)))).prod) ≤ M := by
  -- the erased product
  have hP : (ers.map fun h : ℕ => τ⁻¹ * ε ^ (-(κ * (h : ℝ)))).prod ≤
      τ ^ (-(V * n)) * ε ^ (-(κ * (CE * n))) := by
    rw [QPBX.prod_erased _ _ _ hε0]
    have h1 : τ⁻¹ ^ ers.length ≤ τ ^ (-(V * n)) := by
      rw [← Real.rpow_natCast, Real.inv_rpow hτ0.le, ← Real.rpow_neg hτ0.le]
      apply Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1
      linarith
    have h2 : ε ^ (-(κ * ((ers.sum : ℕ) : ℝ))) ≤ ε ^ (-(κ * (CE * n))) := by
      apply Real.rpow_le_rpow_of_exponent_ge hε0 hε1
      have := mul_le_mul_of_nonneg_left hsum hκ
      linarith
    exact mul_le_mul h1 h2 (Real.rpow_pos_of_pos hε0 _).le (Real.rpow_pos_of_pos hτ0 _).le
  -- the bracket is a power of the constant
  have hpow : Real.exp (Cb * n) * Real.exp (Cb * n) * ε ^ ((n : ℝ) - ρ * n) *
      (τ ^ (-(V * n)) * ε ^ (-(κ * (CE * n)))) =
        (Real.exp (2 * Cb) * ε ^ (1 - ρ - κ * CE) * τ ^ (-V)) ^ n := by
    have e1 : Real.exp (Cb * n) * Real.exp (Cb * n) = Real.exp (2 * Cb) ^ n := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      ring
    have e2 : ε ^ ((n : ℝ) - ρ * n) * ε ^ (-(κ * (CE * n))) = (ε ^ (1 - ρ - κ * CE)) ^ n := by
      rw [← Real.rpow_add hε0, ← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
      congr 1
      ring
    have e3 : τ ^ (-(V * n)) = (τ ^ (-V)) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]
      congr 1
      ring
    rw [mul_pow, mul_pow, ← e1, ← e2, ← e3]
    ring
  have hbase : 0 ≤ Real.exp (2 * Cb) * ε ^ (1 - ρ - κ * CE) * τ ^ (-V) :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hε0 _).le)
      (Real.rpow_pos_of_pos hτ0 _).le
  have hle1 : (Real.exp (2 * Cb) * ε ^ (1 - ρ - κ * CE) * τ ^ (-V)) ^ n ≤ 1 :=
    pow_le_one₀ hbase hr
  have hA0 : 0 ≤ Real.exp (Cb * n) * Real.exp (Cb * n) * ε ^ ((n : ℝ) - ρ * n) :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.rpow_pos_of_pos hε0 _).le
  have hbr : Real.exp (Cb * n) * Real.exp (Cb * n) * ε ^ ((n : ℝ) - ρ * n) *
      (ers.map fun h : ℕ => τ⁻¹ * ε ^ (-(κ * (h : ℝ)))).prod ≤ 1 :=
    calc _ ≤ Real.exp (Cb * n) * Real.exp (Cb * n) * ε ^ ((n : ℝ) - ρ * n) *
          (τ ^ (-(V * n)) * ε ^ (-(κ * (CE * n)))) := mul_le_mul_of_nonneg_left hP hA0
      _ ≤ 1 := by rw [hpow]; exact hle1
  calc Real.exp (Cb * n) * (M * Real.exp (Cb * n) * ε ^ ((n : ℝ) - ρ * n) *
        (ers.map fun h : ℕ => τ⁻¹ * ε ^ (-(κ * (h : ℝ)))).prod)
      = M * (Real.exp (Cb * n) * Real.exp (Cb * n) * ε ^ ((n : ℝ) - ρ * n) *
        (ers.map fun h : ℕ => τ⁻¹ * ε ^ (-(κ * (h : ℝ)))).prod) := by ring
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hbr hM
    _ = M := mul_one M

/-- **`e^{C_bx n} · ubound ≤ M_t`** at a shell, from `e^{2C_bx} ε^{1−ρ−κC_E} τ₀^{−V} ≤ 1` (the growth
condition of the Type II price, `QUCovTriv.factor_le_one`'s form with `C = 2 C_bx`). -/
theorem small_of_r (c : QPBX.Consts) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1)
    (hκ : 0 ≤ (F.P γ).κ) (hV : 0 ≤ c.V) (hCE : 0 ≤ c.CE)
    (hr : Real.exp (2 * c.Cbx) * (F.P γ).ε ^ (1 - c.ρ - (F.P γ).κ * c.CE) *
      (F.n γ).τ0 ^ (-c.V) ≤ 1)
    (hM : 0 ≤ Weak.tM (F.Pr γ ω) (St F γ ω L j) i t) :
    Real.exp (c.Cbx * grade F γ ω L j i) * QPBXA.ubound (F := F) (γ := γ) c L ω j i t ≤
      Weak.tM (F.Pr γ ω) (St F γ ω L j) i t := by
  have hn0 : (0 : ℝ) ≤ (grade F γ ω L j i : ℝ) := Nat.cast_nonneg _
  have hlen : ((QPBXA.ersMax c (grade F γ ω L j i)).length : ℝ) ≤ c.V * (grade F γ ω L j i : ℝ) := by
    rw [QPBXA.ersMax_length]
    exact Nat.floor_le (mul_nonneg hV hn0)
  have hsum : (((QPBXA.ersMax c (grade F γ ω L j i)).sum : ℕ) : ℝ) ≤
      c.CE * (grade F γ ω L j i : ℝ) :=
    le_trans (by exact_mod_cast QPBXA.ersMax_sum_le c (grade F γ ω L j i))
      (Nat.floor_le (mul_nonneg hCE hn0))
  exact small_core hε0 hε1 hτ0 hτ1 hκ hM hlen hsum hr

/-! ## 3. At `F3` -/

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- **The growth condition on the range of `F3`** (upstream's band `r_II ≤ e^{−λ}/12`, `rII_band_FX`;
the proof of `QUCovFin.r_F2` at `F3`), in the form of `small_of_r` at `c = cBX q` (`2 C_bx = C_T2`). -/
theorem r_F3 (hS : 0 < q.S) {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) :
    Real.exp (2 * (QXFinal3.cBX q).Cbx) * ((QXFinal3.F3 P q).P γ).ε ^
        (1 - (QXFinal3.cBX q).ρ - ((QXFinal3.F3 P q).P γ).κ * (QXFinal3.cBX q).CE) *
      ((QXFinal3.F3 P q).n γ).τ0 ^ (-(QXFinal3.cBX q).V) ≤ 1 := by
  have hx := QXFinal3.εX3_pos P q hS
  have hε := QXFinal.eps_X hγ
  have hK := QPConstEx.kLegal_T2of P.densityBound q.par1 (QXFinal3.EencOf q)
    (min (QPConstEx.e26 P.densityBound) (QXFinal3.εX3 P q)) γ
  have hII := QPConstEx.rII_band_FX P.densityBound P le_rfl q.par1 (QXFinal3.EencOf q) hx
    (QXFinal3.εX3_le_II P q) hγ
  have hII1 : QPT2Cat.rII P (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ ≤ 1 :=
    hII.trans (QPConstEx.exp_lam_div_le.trans (by norm_num))
  have h := QUCovTriv.r_le_one_of_rII P (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ hK
    (by simp only [QPT2Cat.kOf, QPConstEx.T2of, QPConstEx.K2, QPConstEx.CsigT2]; norm_num)
    (QPConstEx.Ecat_T2of P.densityBound q.par1 (QXFinal3.EencOf_nonneg q)) hε.1 hε.2 hII1
  have e2 : 2 * (QXFinal3.cBX q).Cbx = QPConstEx.CT2 := by
    show 2 * (QPConstEx.CT2 / 2) = QPConstEx.CT2
    ring
  rw [e2]
  exact h

/-- **At `F3`: the Type II fields of `QUFin.RemainingNow` exclude every capped shell whose surviving
terms can be fully erased** (`hwin`, `hbud` at that shell; FLOW-D's constants `hq`). KEPT is not used. -/
theorem noCap_F3 (hS : 0 < q.S) (hq : q.cO = 20000 ∧ q.cB = 50000 ∧ q.cW = 70000) {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ)
    (hfiber : ∃ K Cw ρw : ℝ, 0 ≤ K ∧ Cw ≤ QPConstEx.CT2 / 2 ∧ ρw ≤ QPConstEx.ρT2 ∧
      StructStmtC (YRuleF3C P q γ) K ∧ WeightStmtC (YRuleF3C P q γ) K Cw ρw ∧
      FiberSymStmtC (YRuleF3C P q γ))
    (hOR : OpsRunStmtC (YRuleF3C P q γ) 2000) (hBR : BitsRunStmtC (YRuleF3C P q γ) 50000)
    (hLR : LabRunStmtC (YRuleF3C P q γ) 35000)
    {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx}
    {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx}
    (hwin : ∀ τ ∈ ltsC (toLExpC (YRuleF3C P q γ)) L ω j i t,
      QPBXY.rowsAll (plusRun (QXFinal3.F3 P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω) (toL τ) ≤
        QPBXY.eFac (QXFinal3.F3 P q) γ (ersOfC (QXFinal3.F3 P q) γ L ω (fun _ => false) τ))
    (hbud : ∀ τ ∈ ltsC (toLExpC (YRuleF3C P q γ)) L ω j i t,
      (((ersOfC (QXFinal3.F3 P q) γ L ω (fun _ => false) τ).sum : ℕ) : ℝ) ≤
          (QXFinal3.cBX q).CE * grade (QXFinal3.F3 P q) γ ω L j i ∧
        ((ersOfC (QXFinal3.F3 P q) γ L ω (fun _ => false) τ).length : ℝ) ≤
          (QXFinal3.cBX q).V * grade (QXFinal3.F3 P q) γ ω L j i) :
    ¬ CapFail (QXFinal3.F3 P q) γ L ω j i t := by
  obtain ⟨K, Cw, ρw, hK0, hCw, hρ, h1, h3, h4⟩ := hfiber
  have hε := QXFinal.eps_X hγ
  have hc0 : 0 ≤ q.cO ∧ 0 ≤ q.cB ∧ 0 ≤ q.cW := by
    rw [hq.1, hq.2.1, hq.2.2]; norm_num
  have hc : (20 * q.cO + 2 * q.cB + 3 * q.cW + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2 := by
    rw [hq.1, hq.2.1, hq.2.2]; exact QPBXFlow.row_new
  have hF : FlowStmtC (YRuleF3C P q γ) (QXFinal3.cBX q) :=
    flowStmt_of_partsC QPBXFlowOps.opsC QPBXFlowBits.bitsC hOR hBR hLR
      (by show (2000 : ℝ) ≤ q.cO; rw [hq.1]; norm_num)
      (by show (50000 : ℝ) ≤ q.cB; rw [hq.2.1])
      (by show 2 * (35000 : ℝ) ≤ q.cW; rw [hq.2.2]; norm_num)
  have hC : CountBC (toLExpC (YRuleF3C P q γ)) (QXFinal3.cBX q) :=
    countBC_of_code QPBXM4C.hCodeCount hF
      (fun L ω j i t => ⟨pivRC (YRuleF3C P q γ) L ω j i t, fun _ => rfl⟩)
      (fun L _ _ _ _ τ => hWordFlowCC L _ _ _ _ _ τ) (QPBXW3.grade_one_F3 hγ) hc0 hc
  have hκ : 0 ≤ ((QXFinal3.F3 P q).P γ).κ := QXFinal3.kappa_nonneg P q γ
  refine noCap_of_frozen (YRuleF3C P q γ) (QXFinal3.cBX q) hK0 h1 h3 h4 hC hCw hρ hε.1 hε.2
    (QPConstEx.τT_pos _) (QPConstEx.τT_le_one _) hκ hwin hbud ?_
  exact small_of_r (QXFinal3.cBX q) hε.1 hε.2 (QPConstEx.τT_pos _) (QPConstEx.τT_le_one _) hκ
    (by show (0 : ℝ) ≤ QPConstEx.VT2; norm_num [QPConstEx.VT2])
    (by show (0 : ℝ) ≤ QPConstEx.CET2; norm_num [QPConstEx.CET2]) (r_F3 hS hγ)

/-! ## 4. Upstream's TERMS-C risk 2 (the `cutY` grade guard) at capped shells -/

/-- A selected record's grade is below `b_k = a_{k+1}` (W1: the selection window `[a_k, b_k)`). -/
theorem grade_lt_of_sel {P' : Params} {L : ℕ} {X : State L} {i : X.ord.idx}
    (hi : i ∈ Weak.sel P' X) : (X.ord.entry i).grade < P'.a (X.k + 1) := by
  unfold Weak.sel at hi
  split at hi
  · rename_i h
    exact ((Set.Finite.mem_toFinset h).1 hi).2
  · simp at hi

/-- **At a capped shell of `F3` (step `j`, root grade `n`), every record selected at an earlier step
`j' < j` has grade `< n`** (`< a_{j'+2} ≤ a_{j+1} ≤ n`): a crowded colleague of the root's tree, selected
at its own earlier clock, always passes `QPBXY.StopNote`'s guard `m.grade < n` when its note carries its
grade. So `BX_workorder5_termsC.md` §5 risk 2 cannot occur at a capped shell. -/
theorem grade_sel_lt_root_F3 {γ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx}
    (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t) {j' : ℕ} (hj : j' < j)
    {g : (St (QXFinal3.F3 P q) γ ω L j').ord.idx}
    (hg : g ∈ Weak.sel ((QXFinal3.F3 P q).Pr γ ω) (St (QXFinal3.F3 P q) γ ω L j')) :
    ((St (QXFinal3.F3 P q) γ ω L j').ord.entry g).grade < grade (QXFinal3.F3 P q) γ ω L j i := by
  have h1 := grade_lt_of_sel hg
  have h2 := PX.ST.sel_grade_ge ((QXFinal3.F3 P q).Pr γ ω) (St (QXFinal3.F3 P q) γ ω L j) i hf.2.2.1
  have hk : (St (QXFinal3.F3 P q) γ ω L j).k = 1 + j := runStW_clock _ _ _ _ _ _ j
  have hk' : (St (QXFinal3.F3 P q) γ ω L j').k = 1 + j' := runStW_clock _ _ _ _ _ _ j'
  rw [hk'] at h1
  rw [hk] at h2
  have hmono : ((QXFinal3.F3 P q).Pr γ ω).a (1 + j' + 1) ≤ ((QXFinal3.F3 P q).Pr γ ω).a (1 + j) := by
    show QPConstEx.aT (1 + j' + 1) ≤ QPConstEx.aT (1 + j)
    exact QPConstEx.aT_strictMono.monotone (by omega)
  show _ < ((St (QXFinal3.F3 P q) γ ω L j).ord.entry i).grade
  omega

end F3

end QUFinAudTC
