import imbrie.QXFinal3
import imbrie.QPDRP9
import imbrie.QPBXYConst
import imbrie.QPBXFlowWO
import imbrie.QPBXYKerK
import imbrie.QUY1F3
import imbrie.QUGaugeMeas
import imbrie.QUWt

/-!
# QUConst · the parameter conditions of FIN3, in Lean (worker CONST)

Round "upstream" (2026-12-07), task CONST. Log: `QU_CONST_log.md`.

FIN3 (`QXFinal3`) fixes the family `F3 P q = FX ρ₀ (εX3 P q)` from a parameter record
`q : QXFinal3.Par = ⟨par1, S, M, cO, cB, cW, δ, CQ⟩`. The consumers of `Remaining3` and of its
newer assemblies take conditions on `q` (and on constants that do not depend on `q`). This file

1. lists every condition on `q` as a field of `CondQ P q`, with the theorem that takes it;
2. lists the `q`-independent numeric rows as `CondRows` (each proved by the upstream lemma named),
   and states and PROVES the τ₀-to-ε loss row of PREFIX-S (`TauRow`, `tauRow_of`: it holds with
   slack in Lean's family, for every law and every `q` with `S > 0`);
3. exhibits ONE explicit parameter record `qStar` and proves `CondQ P qStar` for every law `P`
   (`condQ_qStar`), together with `CondRows` (`condRows`): the listed conditions are jointly
   satisfiable, and the cut is positive (`cut_pos_qStar`).

No incompatibility was found among the listed conditions (log §2).
-/

set_option autoImplicit false

noncomputable section
open scoped NNReal

namespace QUConst

open QXFinal3

/-! ## 1. The conditions on `q` -/

/-- **The conditions on FIN3's parameter record `q`**, one field per consumer. -/
structure CondQ (P : ImbrieModel.DisorderLaw) (q : Par) : Prop where
  /-- `QXFinal3.Remaining3.S_pos` (the interaction budget; also `εX3_pos`). -/
  S_pos : 0 < q.S
  /-- `QPDRP10.runConst_F3`, `QXFinal3.drT1Hyp''_of_cut3` (`hδ0`), `QPDRL.drT1HypPair_F3` (through
  `RunConstStmt`). -/
  δ_pos : 0 < q.δ
  /-- `QPDRP9.card_F3`: `C_Q ≥ cQneed F3 = 3 (G + 2 (K_cmp + C_inv + H)) + 21`. -/
  CQ_ge : QPDRP9.cQneed (F3 P q) ≤ (q.CQ : ℝ)
  /-- `QPBXW3.bx_F3_of_pieces`, `QPBXY.bx_F3_Y` (`hc0`). -/
  flow_nonneg : 0 ≤ q.cO ∧ 0 ≤ q.cB ∧ 0 ≤ q.cW
  /-- `QPBXW3.bx_F3_of_pieces`, `QPBXY.bx_F3_Y` (`hc`, the ASM row): the code bits fit in
  `C_bx = C_T2 / 2 = 5·10⁵`. -/
  asm_row : (20 * q.cO + 2 * q.cB + 3 * q.cW + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2
  /-- The flow constants are pinned: `c_O = 20000`, `c_B = 50000`, `c_W = 70000` (re-pinned
  2026-12-08 from `(2000, 10⁵, 1.5·10⁵)`, log `QP_REPIN_log.md`). -/
  flow_eq : q.cO = 20000 ∧ q.cB = 50000 ∧ q.cW = 70000
  /-- `QUMRunClock.runMeasT_F3` (the route to `meas` through the run's measurability): the gate
  function of the completed split is Borel (at `fpT`: `QUGaugeMeas.fpT_borel`). -/
  ϑ_meas : Measurable q.par1.ϑ
  /-- `QUGaugeMeas.fpT_borel`'s other two functions (Borel cutoffs of the split), needed by any proof
  of the primitive hypothesis of `QUMRunClock`. -/
  cut_meas : Measurable q.par1.cut ∧ Measurable q.par1.ψ

/-! ## 2. The `q`-independent rows -/

/-- **The numeric rows of BX, FIBER, Y and QUWt that do not depend on `q`**, each the hypothesis
or the conclusion of the upstream lemma named in its docstring. -/
structure CondRows : Prop where
  /-- `QPBXY.CE_kT_le` (`hCE` of `QUY2Iface.const_rows`): `C_E(k_T, V) ≤ 34263` (slack 0.16). -/
  CE : QUY2Erase.CE QPBXY.kT QPConstEx.VT2 ≤ QPConstEx.CET2
  /-- `QUY2Iface.const_rows` at `k_T` (`QPBXY.const_rows_kT`). -/
  rows_kT : QUY2Count.VcT ≤ QPConstEx.VT2 ∧ QUY2Erase.CE QPBXY.kT QUY2Count.VcT ≤ QPConstEx.CET2
  /-- FIBER's `ρ` row (`QPBXY.rho_row`). -/
  rho : QPBXY.ρwT ≤ QPConstEx.ρT2
  /-- `QUY1F3.rho_row_F3`. -/
  rho_F3 : (4 + 2 / (2 / 3 : ℝ)) * (1 / 20) + 2 * 0 / (3 * 40) ≤ QPConstEx.ρT2
  /-- FIBER's `C` row (`QPBXY.C_row`) at its admissible inputs `log K, log C_χ ≤ 10⁵`,
  `C_pre ≤ 10⁴`. -/
  C_row : ∀ lK lχ Cpre : ℝ, lK ≤ 10 ^ 5 → lχ ≤ 10 ^ 5 → Cpre ≤ 10 ^ 4 →
    2 * lK + 2 * lχ + Cpre + 1 ≤ QPConstEx.CT2 / 2
  /-- `QPBXYKerK.kerK`: the divided-difference constant of the cutoff has `log K ≤ 10⁵`. -/
  kerK : ∃ K : ℝ, 0 ≤ K ∧ Real.log K ≤ 10 ^ 5 ∧ QPBXW3.DDb ImbrieModel.Birth.Stage.Cutoff.witness K
  /-- `QUWt.hV_F3` at every `q` and every offset `e₀ ≤ 32`. -/
  hV : ∀ (q : Par) (e₀ : ℕ), (e₀ : ℝ) ≤ 32 → 3 / 8 + (e₀ : ℝ) / 40 ≤ (cBX q).V
  /-- `QUWt.hCbx_F3` at every `q`, offsets `d₀ + e₀ ≤ 120`, `1 ≤ K, C_χ` with logs `≤ 10⁵`. -/
  hCbx : ∀ (q : Par) (d₀ e₀ : ℕ), (d₀ : ℝ) + e₀ ≤ 120 → ∀ K Cχ : ℝ, Real.log K ≤ 10 ^ 5 →
    Real.log Cχ ≤ 10 ^ 5 → 1 ≤ K → 1 ≤ Cχ →
      (3 / 2 + (d₀ : ℝ) / 40) * Real.log K + (3 / 8 + (e₀ : ℝ) / 40) * Real.log Cχ ≤ (cBX q).Cbx

/-- **The `q`-independent rows hold** (all from upstream lemmas). -/
theorem condRows : CondRows where
  CE := QPBXY.CE_kT_le
  rows_kT := QPBXY.const_rows_kT
  rho := QPBXY.rho_row
  rho_F3 := QUY1F3.rho_row_F3
  C_row := fun lK lχ Cpre hK hχ hp => QPBXY.C_row lK lχ Cpre hK hχ hp
  kerK := QPBXYKerK.kerK
  hV := fun q _ he => QUWt.hV_F3 q he
  hCbx := fun q _ _ hde _ _ hK hχ hK1 hχ1 => QUWt.hCbx_F3 q hde hK hχ hK1 hχ1

/-- **The τ₀-to-ε loss row of PREFIX-S** (`BX_workorder4_y.md` §3, "Loss row (doc only, not yet a
Lean lemma)"): `τ₀⁻¹ ≤ ε^{−6·10⁻⁶}` on the range of the family. Stated here; NOT proved (log §3). -/
def TauRow (P : ImbrieModel.DisorderLaw) (q : Par) : Prop :=
  ∀ γ, (F3 P q).InRange γ → ((F3 P q).bp.τ0)⁻¹ ≤ ((F3 P q).P γ).ε ^ (-(6 / 10 ^ 6 : ℝ))

/-- **The τ₀-to-ε row holds for every law and every `q` with `S > 0`.** In Lean's family the mask
level and the prefix cut share the factor `E26 = e^{−(λ_T+3) a_1}`: `τ₀ = E26/(4(ρ₀+1))`,
`y26 = E26/(44 (N_pre+1)(ρ₀+1))`, and the range has `ε < e26 = y26^{1/κ_T}`, `κ_T = 5·10⁻⁶`. So
`ε^{−6·10⁻⁶} ≥ y26^{−6/5} ≥ y26^{−1} ≥ τ₀^{−1}` (slack: a factor `11 (N_pre+1)` and the power
`6/5`). -/
theorem tauRow_of (P : ImbrieModel.DisorderLaw) (q : Par) (hS : 0 < q.S) : TauRow P q := by
  intro γ hγ
  have hε0 : 0 < QPConstEx.epsOf γ := QPConstEx.epsOf_pos hγ.1
  have hεe : QPConstEx.epsOf γ ≤ QPConstEx.e26 P.densityBound :=
    ((QPConstEx.eps_lt_x (QXFinal.FX_pos (εX3_pos P q hS)) hγ).trans_le (min_le_left _ _)).le
  show (QPConstEx.τT P.densityBound)⁻¹ ≤ QPConstEx.epsOf γ ^ (-(6 / 10 ^ 6 : ℝ))
  have hρ0 : (0 : ℝ) ≤ (P.densityBound : ℝ) := P.densityBound.2
  have hN : (0 : ℝ) ≤ (QPPre.Npre 40 : ℝ) := Nat.cast_nonneg _
  have hl := QPConstEx.lamT_pos
  have hY0 : 0 < QPConstEx.y26 P.densityBound := QPConstEx.y26_pos _
  have he := Real.exp_pos ((QPConstEx.lamT + 3) * (QPConstEx.aT 1 : ℝ))
  have he1 : 1 ≤ Real.exp ((QPConstEx.lamT + 3) * (QPConstEx.aT 1 : ℝ)) :=
    Real.one_le_exp (mul_nonneg (add_nonneg hl.le (by norm_num)) (Nat.cast_nonneg _))
  have hτ : (QPConstEx.τT P.densityBound)⁻¹ =
      4 * ((P.densityBound : ℝ) + 1) * Real.exp ((QPConstEx.lamT + 3) * (QPConstEx.aT 1 : ℝ)) := by
    unfold QPConstEx.τT
    rw [inv_div, neg_mul, Real.exp_neg, div_inv_eq_mul, mul_assoc]
  have hYinv : (QPConstEx.y26 P.densityBound)⁻¹ = 44 * ((QPPre.Npre 40 : ℝ) + 1) *
      ((P.densityBound : ℝ) + 1) * Real.exp ((QPConstEx.lamT + 3) * (QPConstEx.aT 1 : ℝ)) := by
    unfold QPConstEx.y26 QPConstEx.E26
    rw [inv_div, neg_mul, Real.exp_neg, div_inv_eq_mul, mul_assoc, mul_assoc]
  have hρ1 : (1 : ℝ) ≤ (P.densityBound : ℝ) + 1 := le_add_of_nonneg_left hρ0
  have hρ1_0 : (0 : ℝ) ≤ (P.densityBound : ℝ) + 1 := add_nonneg hρ0 zero_le_one
  have hX : (0 : ℝ) ≤ ((P.densityBound : ℝ) + 1) *
      Real.exp ((QPConstEx.lamT + 3) * (QPConstEx.aT 1 : ℝ)) := mul_nonneg hρ1_0 he.le
  have hge : 4 * ((P.densityBound : ℝ) + 1) *
      Real.exp ((QPConstEx.lamT + 3) * (QPConstEx.aT 1 : ℝ)) ≤ (QPConstEx.y26 P.densityBound)⁻¹ := by
    rw [hYinv, mul_assoc 4, mul_assoc (44 * _)]
    have h44 : (4 : ℝ) ≤ 44 * ((QPPre.Npre 40 : ℝ) + 1) :=
      le_trans (by norm_num : (4 : ℝ) ≤ 44 * 1)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hN) (by norm_num))
    exact mul_le_mul_of_nonneg_right h44 hX
  have hY1 : 1 ≤ (QPConstEx.y26 P.densityBound)⁻¹ := by
    refine le_trans ?_ hge
    rw [mul_assoc 4]
    exact le_trans (by norm_num : (1 : ℝ) ≤ 4 * (1 * 1))
      (mul_le_mul_of_nonneg_left (mul_le_mul hρ1 he1 zero_le_one hρ1_0) (by norm_num))
  have h3 : (QPConstEx.y26 P.densityBound)⁻¹ ≤ (QPConstEx.y26 P.densityBound)⁻¹ ^ (6 / 5 : ℝ) := by
    calc (QPConstEx.y26 P.densityBound)⁻¹ = (QPConstEx.y26 P.densityBound)⁻¹ ^ (1 : ℝ) :=
          (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have h2 : QPConstEx.e26 P.densityBound ^ (-(6 / 10 ^ 6 : ℝ)) =
      (QPConstEx.y26 P.densityBound)⁻¹ ^ (6 / 5 : ℝ) := by
    unfold QPConstEx.e26
    rw [← Real.rpow_mul hY0.le, Real.inv_rpow hY0.le, ← Real.rpow_neg hY0.le]
    congr 1
    unfold QPConstEx.κT
    norm_num
  have h1 : QPConstEx.e26 P.densityBound ^ (-(6 / 10 ^ 6 : ℝ)) ≤
      QPConstEx.epsOf γ ^ (-(6 / 10 ^ 6 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hε0 hεe (by norm_num)
  rw [hτ]
  exact hge.trans (h3.trans (h2.symm.le.trans h1))

/-! ## 3. One explicit parameter record -/

/-- **The parameter record**: `par1 = fpT` (FIN3's `q3`), `S = 1`, `M = 20` (BX log §5), flow
constants `c_O = 20000`, `c_B = 50000`, `c_W = 70000` (re-pinned 2026-12-08 from FLOW-D's
`(2000, 10⁵, 1.5·10⁵)`, log `QP_REPIN_log.md`), `δ = 1`, `C_Q = 254873`. -/
def qStar : Par := ⟨QPConstEx.fpT, 1, 20, 20000, 50000, 70000, 1, 254873⟩

/-- `cQneed F3 = 1784109/7 ≈ 254872.71` at every law (the family's `G = 216`, `K_cmp = 12145`,
`C_inv = 210`, `q₋ = 17/10` do not depend on `q` or on the law). -/
theorem cQneed_F3 (P : ImbrieModel.DisorderLaw) (q : Par) :
    QPDRP9.cQneed (F3 P q) = 1784109 / 7 := by
  show 3 * ((216 : ℝ) + 2 * (((12145 : ℕ) : ℝ) + ((210 : ℕ) : ℝ) +
    (((210 + 12145 + 3 : ℕ) : ℝ) * (17 / 10) / (17 / 10 - 1)))) + 21 = 1784109 / 7
  norm_num

/-- **Every listed condition on `q` holds at `qStar`**, for every law. -/
theorem condQ_qStar (P : ImbrieModel.DisorderLaw) : CondQ P qStar where
  S_pos := by show (0 : ℝ) < 1; norm_num
  δ_pos := by show (0 : ℝ) < 1; norm_num
  CQ_ge := by
    rw [cQneed_F3]
    show (1784109 / 7 : ℝ) ≤ ((254873 : ℝ≥0) : ℝ)
    push_cast
    norm_num
  flow_nonneg := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [qStar]
  asm_row := QPBXFlow.row_new
  flow_eq := ⟨rfl, rfl, rfl⟩
  ϑ_meas := QUGaugeMeas.fpT_borel.2.2
  cut_meas := ⟨QUGaugeMeas.fpT_borel.1, QUGaugeMeas.fpT_borel.2.1⟩

/-- The cut of FIN3 is positive at `qStar`. -/
theorem cut_pos_qStar (P : ImbrieModel.DisorderLaw) : 0 < εX3 P qStar :=
  εX3_pos P qStar (condQ_qStar P).S_pos

/-- **The listed conditions are jointly satisfiable**: one parameter record satisfies all the
conditions on `q`, the `q`-independent rows hold, the τ₀-to-ε row holds, and the cut is
positive. -/
theorem conditions_satisfiable (P : ImbrieModel.DisorderLaw) :
    ∃ q : Par, CondQ P q ∧ CondRows ∧ TauRow P q ∧ 0 < εX3 P q :=
  ⟨qStar, condQ_qStar P, condRows, tauRow_of P qStar (condQ_qStar P).S_pos, cut_pos_qStar P⟩

end QUConst

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QUConst
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open QXFinal3

structure CondQg (P : ImbrieModel.DisorderLaw) (q : Par) : Prop where
  /-- `QXFinal3.Remaining3.S_pos` (the interaction budget; also `εX3g_pos`). -/
  S_pos : 0 < q.S
  /-- `QPDRP10.runConst_F3`, `QXFinal3.drT1Hyp''_of_cut3` (`hδ0`), `QPDRL.drT1HypPair_F3` (through
  `(RunConstStmtg Crec)`). -/
  δ_pos : 0 < q.δ
  /-- `QPDRP9.card_F3g`: `C_Q ≥ cQneed (F3g Crec) = 3 (G + 2 (K_cmp + C_inv + H)) + 21`. -/
  CQ_ge : QPDRP9.cQneed (F3g Crec P q) ≤ (q.CQ : ℝ)
  /-- `QPBXW3.bx_F3_of_pieces`, `QPBXY.bx_F3_Y` (`hc0`). -/
  flow_nonneg : 0 ≤ q.cO ∧ 0 ≤ q.cB ∧ 0 ≤ q.cW
  /-- `QPBXW3.bx_F3_of_pieces`, `QPBXY.bx_F3_Y` (`hc`, the ASM row): the code bits fit in
  `C_bx = C_T2 / 2 = 5·10⁵`. -/
  asm_row : (20 * q.cO + 2 * q.cB + 3 * q.cW + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2
  /-- The flow constants are pinned: `c_O = 20000`, `c_B = 50000`, `c_W = 70000` (re-pinned
  2026-12-08 from `(2000, 10⁵, 1.5·10⁵)`, log `QP_REPIN_log.md`). -/
  flow_eq : q.cO = 20000 ∧ q.cB = 50000 ∧ q.cW = 70000
  /-- `QUMRunClock.runMeasT_F3` (the route to `meas` through the run's measurability): the gate
  function of the completed split is Borel (at `fpT`: `QUGaugeMeas.fpT_borel`). -/
  ϑ_meas : Measurable q.par1.ϑ
  /-- `QUGaugeMeas.fpT_borel`'s other two functions (Borel cutoffs of the split), needed by any proof
  of the primitive hypothesis of `QUMRunClock`. -/
  cut_meas : Measurable q.par1.cut ∧ Measurable q.par1.ψ

end QUConst
namespace QUConst
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QXFinal3

theorem cQneed_F3g (P : ImbrieModel.DisorderLaw) (q : Par) :
    QPDRP9.cQneed (F3g Crec P q) = 1784109 / 7 := by
  show 3 * ((216 : ℝ) + 2 * (((12145 : ℕ) : ℝ) + ((210 : ℕ) : ℝ) +
    (((210 + 12145 + 3 : ℕ) : ℝ) * (17 / 10) / (17 / 10 - 1)))) + 21 = 1784109 / 7
  norm_num

theorem condQ_qStarg (P : ImbrieModel.DisorderLaw) : (CondQg Crec) P qStar where
  S_pos := by show (0 : ℝ) < 1; norm_num
  δ_pos := by show (0 : ℝ) < 1; norm_num
  CQ_ge := by
    rw [(cQneed_F3g (Crec := Crec))]
    show (1784109 / 7 : ℝ) ≤ ((254873 : ℝ≥0) : ℝ)
    push_cast
    norm_num
  flow_nonneg := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [qStar]
  asm_row := QPBXFlow.row_new
  flow_eq := ⟨rfl, rfl, rfl⟩
  ϑ_meas := QUGaugeMeas.fpT_borel.2.2
  cut_meas := ⟨QUGaugeMeas.fpT_borel.1, QUGaugeMeas.fpT_borel.2.1⟩

end QUConst
