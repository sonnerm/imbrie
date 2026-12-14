import imbrie.QPBXEncGAsm
import imbrie.QPBXTCCresFin
import imbrie.QPBXTCWeightCoreFin
import imbrie.QPBXTCWeightLeafRes
import imbrie.QPBXTCWeightEq
import imbrie.QPBXTCWeightLeafPre
import imbrie.QPBXLabDR
import imbrie.QPRun
import imbrie.QPBXTermsCAsm
import imbrie.QPBXEncGRec
import imbrie.QPBXEncGRun
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTCLinkFin
import imbrie.QPBXTCStopRule

/-! # QPBXEncGNow · `bx` over the rule-2 code at `F3`, for a general `q`, and the constants

Round of 2026-12-08; log `QP_ENCG_log.md`. No existing file is edited; `QUConst.qStar` and
`QUConst.CondQ` are untouched.

* `bx_F3_Q2`: `QPBXEncF.bx_F3_Q` with `toTermF2` (REC-F2, CODE-INJ-F2, KEPT-F2, OPS-CF2, BITS-CF2
  proved, so no longer hypotheses).
* `bx_open_Q2`: every proved hypothesis discharged. Open: PORT-RUN-2 at `Kp`, BITS-RUN-F at `Kf`,
  LAB-RUN-F2 at `Kw`, SEL-CERT, and the conditions on `q`.
* `bx_open_Q2_cp`: PORT-RUN-2 replaced by CONJ-SUM-2 at `Kc` (`Kp = 151/4 + Kc`), threshold
  `755 + 8 Kc ≤ c_O`.
* Constants: `row_Q2` (the ASM row at `(c_O, c_B, c_W) = (20000, 50000, 70000)`), `consts_ok`
  (thresholds at `Kc ≤ 19245/8`, `Kf ≤ 49849/2`, `Kw ≤ 35000`), `bx_Q2_cand` (the assembly at any
  `q` carrying these three values; qStar's since the 2026-12-08 re-pin), `kc_qStar` (at the old
  pin `c_O = 2000` the `conj` budget was `Kc ≤ 1245/8 = 155.625`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun
open QPBXTC QPBXEncGRec QPBXEncGRun QPBXEncGAsm

namespace QPBXEncGNow

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}
open QPBXTCLink QPBXTCStop

/-- **`bx` at `YRuleF3CO` over `toTermF2` for a general `q`.** -/
theorem bx_F3_Q2 {Ko Kp Kf Kw : ℝ}
    (hW : ∀ γ, (QXFinal3.F3 P q).InRange γ → ∃ K Cw ρw : ℝ, 0 ≤ K ∧
      Cw ≤ QPConstEx.CT2 / 2 ∧ ρw ≤ QPConstEx.ρT2 ∧ StructStmtC (YRuleF3CO (P := P) (q := q) γ) K ∧
      QPBXTCWeight.WeightStmtC0 (YRuleF3CO (P := P) (q := q) γ) K Cw ρw)
    (hPerm : QPBXLab.DRPermStmt)
    (hRun : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      OpsRunStmtC (YRuleF3CO (P := P) (q := q) γ) Ko ∧
        PortRunStmt2 (YRuleF3CO (P := P) (q := q) γ) Kp ∧
        QPBXEncF.BitsRunFStmt (YRuleF3CO (P := P) (q := q) γ) Kf ∧
        LabRunStmtF2 (YRuleF3CO (P := P) (q := q) γ) Kw)
    (hD : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      DRSelStmtCx (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3)) (QXFinal3.T3 P q)
        (QXFinal3.cBX q))
    (hc0 : 0 ≤ q.cO ∧ 0 ≤ q.cB ∧ 0 ≤ q.cW)
    (hc : (20 * q.cO + 2 * q.cB + 3 * q.cW + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2)
    (hKo : 3 * Ko + 8 * Kp ≤ q.cO) (hKb : 2 * Kf + Ko ≤ q.cB) (hKw : 2 * Kw ≤ q.cW) :
    ∀ γ, (QXFinal3.F3 P q).InRange γ →
      QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q) := by
  intro γ hγ
  obtain ⟨K, Cw, ρw, hK0, hCw, hρ, hS, hWt⟩ := hW γ hγ
  obtain ⟨hOR, hPR, hBR, hLR⟩ := hRun γ hγ
  have hε := QXFinal.eps_X hγ
  have hfib : FiberBC (toLExpF2 (YRuleF3CO (P := P) (q := q) γ)) (QXFinal3.cBX q) :=
    fiber_of_splitF2 hK0 hS (keptF2_of_kept (kept_F3O hγ)) hWt (fiberLenF2 _)
      (budget_YRuleYCx _ _ _ _ _ (by show (0 : ℝ) ≤ QPConstEx.CET2; norm_num [QPConstEx.CET2])
        (by show (0 : ℝ) ≤ QPConstEx.VT2; norm_num [QPConstEx.VT2])) (by rw [add_zero]; exact hCw)
      hρ hε.1 hε.2
      (QPConstEx.τT_pos _) (QPConstEx.τT_le_one _) QPConstEx.κT_pos.le
  have hflow : FlowBC (toLExpF2 (YRuleF3CO (P := P) (q := q) γ)) (QXFinal3.cBX q) :=
    flowStmt_of_partsF2 hOR hPR hBR hLR hKo hKb hKw
  have hsel := rows_dr_of_selCx _ _ _ _ _ (sel_of_splitCx _ _ _ _ _ (rowsAll_F3O γ hγ) (hD γ hγ))
  refine bx_of_yruleF2 (YRuleF3CO (P := P) (q := q) γ) hfib hflow (rowsF2_of_rows hsel.1)
    (drF2_of_dr hPerm hsel.2) (QPBXW3.grade_one_F3 hγ) hc0 hc ?_ ?_
  · show (0 : ℝ) ≤ QPConstEx.CET2
    norm_num [QPConstEx.CET2]
  · show (0 : ℝ) ≤ QPConstEx.VT2
    norm_num [QPConstEx.VT2]

/-- **`bx` over the rule-2 code for a general `q`, every proved hypothesis discharged.** Remaining:
PORT-RUN-2 at `Kp`, BITS-RUN-F at `Kf`, LAB-RUN-F2 at `Kw`, SEL-CERT, the conditions on `q`. -/
theorem bx_open_Q2 {Ko Kp Kf Kw : ℝ} (hKo151 : 151 ≤ Ko)
    (hc0 : 0 ≤ q.cO ∧ 0 ≤ q.cB ∧ 0 ≤ q.cW)
    (hc : (20 * q.cO + 2 * q.cB + 3 * q.cW + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2)
    (hKo : 3 * Ko + 8 * Kp ≤ q.cO) (hKb : 2 * Kf + Ko ≤ q.cB) (hKw : 2 * Kw ≤ q.cW)
    (hPR : ∀ γ, (QXFinal3.F3 P q).InRange γ → PortRunStmt2 (YRuleF3CO (P := P) (q := q) γ) Kp)
    (hBR : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      QPBXEncF.BitsRunFStmt (YRuleF3CO (P := P) (q := q) γ) Kf)
    (hLR : ∀ γ, (QXFinal3.F3 P q).InRange γ → LabRunStmtF2 (YRuleF3CO (P := P) (q := q) γ) Kw)
    (hS : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      QPBXTCSel.SelCertStmt (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3))
        (QXFinal3.T3 P q) QPBXY.kT) :
    ∀ γ, (QXFinal3.F3 P q).InRange γ →
      QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q) :=
  bx_F3_Q2 (P := P) (q := q) (Ko := Ko) (Kp := Kp) (Kf := Kf) (Kw := Kw)
    (fun γ hγ => ⟨QPBXTCStruct.Kst, _, _, QPBXTCStruct.Kst_nonneg,
      (QPBXTCWeightCore.cw_le_16.trans (by norm_num [QPConstEx.CT2])),
      QPBXY.rho_row,
      QPBXTCStruct.struct_rule P q γ hγ _,
      QPBXTCWeightCore.weight0_F3O γ hγ (QPBXTCCresFin.spine_F3 hγ)
        (QPBXTCCresFin.coinc_F3 hγ _) QPBXTCWeightEq.wNEq
        (QPBXTCWeightLeaf.resOneCell_F3 hγ) (QPBXTCWeightLeaf.prefixSharp_F3 hγ)⟩)
    QPBXLabDR.drPerm
    (fun γ hγ => ⟨QPBXRun.opsRun_F3O_K γ hγ (QPBXTCCresFin.spine_F3 hγ)
      (QPBXTCCresFin.coinc_F3 hγ _) hKo151, hPR γ hγ, hBR γ hγ, hLR γ hγ⟩)
    (fun γ hγ => QUFinO.drSel_F3O hγ (QPBXTCCresFin.spine_F3 hγ) (QPBXTCCresFin.coinc_F3 hγ _)
      (hS γ hγ))
    hc0 hc hKo hKb hKw

/-- **`bx` over the rule-2 code with the port count given by CONJ-SUM-2** (`Ko = 151`,
`Kp = 151/4 + Kc`): threshold `755 + 8 Kc ≤ c_O`. -/
theorem bx_open_Q2_cp {Kc Kf Kw : ℝ}
    (hc0 : 0 ≤ q.cO ∧ 0 ≤ q.cB ∧ 0 ≤ q.cW)
    (hc : (20 * q.cO + 2 * q.cB + 3 * q.cW + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2)
    (hKo : 755 + 8 * Kc ≤ q.cO) (hKb : 2 * Kf + 151 ≤ q.cB) (hKw : 2 * Kw ≤ q.cW)
    (hCS : ∀ γ, (QXFinal3.F3 P q).InRange γ → ConjSum2Stmt (YRuleF3CO (P := P) (q := q) γ) Kc)
    (hBR : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      QPBXEncF.BitsRunFStmt (YRuleF3CO (P := P) (q := q) γ) Kf)
    (hLR : ∀ γ, (QXFinal3.F3 P q).InRange γ → LabRunStmtF2 (YRuleF3CO (P := P) (q := q) γ) Kw)
    (hS : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      QPBXTCSel.SelCertStmt (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3))
        (QXFinal3.T3 P q) QPBXY.kT) :
    ∀ γ, (QXFinal3.F3 P q).InRange γ →
      QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q) :=
  bx_open_Q2 (Ko := 151) (Kp := 151 / 4 + Kc) le_rfl hc0 hc (by linarith) hKb hKw
    (fun γ hγ => portRun2_F3O_of_cp γ hγ (QPBXTCCresFin.spine_F3 hγ)
      (QPBXTCCresFin.coinc_F3 hγ _) (hCS γ hγ) le_rfl) hBR hLR hS

end F3

/-! ## The constants -/

/-- **The ASM row at `(c_O, c_B, c_W) = (20000, 50000, 70000)`**: `710001 · log 2 ≈ 492134 ≤ 5·10⁵`. -/
theorem row_Q2 :
    (20 * (20000 : ℝ) + 2 * 50000 + 3 * 70000 + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2 := by
  have h := Real.log_two_lt_d9
  unfold QPConstEx.CT2
  nlinarith

/-- **The numeric instance** (`consts_ok`): at `(c_O, c_B, c_W) = (20000, 50000, 70000)`, the row
holds, the constants are nonnegative, and the three thresholds hold at `Ko = 151` whenever
`Kc ≤ 19245/8 (= 2405.625)`, `Kf ≤ 49849/2 (= 24924.5)`, `Kw ≤ 35000`. -/
theorem consts_ok {Kc Kf Kw : ℝ} (hKc : Kc ≤ 19245 / 8) (hKf : Kf ≤ 49849 / 2) (hKw : Kw ≤ 35000) :
    (20 * (20000 : ℝ) + 2 * 50000 + 3 * 70000 + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2 ∧
      (0 : ℝ) ≤ 20000 ∧ (0 : ℝ) ≤ 50000 ∧ (0 : ℝ) ≤ 70000 ∧
      755 + 8 * Kc ≤ 20000 ∧ 2 * Kf + 151 ≤ 50000 ∧ 2 * Kw ≤ 70000 :=
  ⟨row_Q2, by norm_num, by norm_num, by norm_num, by linarith, by linarith, by linarith⟩

/-- **At the old pin `c_O = 2000` (qStar's before the 2026-12-08 re-pin to `20000`, `QP_REPIN_log.md`)
the `conj` budget is `Kc ≤ 1245/8 = 155.625`** (and it is exactly
this: the threshold of `bx_open_Q2_cp` is `755 + 8 Kc ≤ c_O`). -/
theorem kc_qStar (Kc : ℝ) : 755 + 8 * Kc ≤ 2000 ↔ Kc ≤ 1245 / 8 := by
  constructor <;> intro h <;> linarith

/-- **The paper constant of LIVE-MASS (`Kl = 1051`, unverified) through the bridge**: with
`Kc = 2 Kl + Ka` the changed constants leave `Ka ≤ 19245/8 − 2102 = 2429/8 ≈ 303.6`; qStar's
`c_O` would need `2 Kl + Ka ≤ 155.625`, i.e. it fails already at `Ka = 0` for any `Kl > 77.8`. -/
theorem kc_via_Kl (Ka : ℝ) : 2 * 1051 + Ka ≤ 19245 / 8 ↔ Ka ≤ 2429 / 8 := by
  constructor <;> intro h <;> linarith

section Cand
variable {P : DisorderLaw} {q : QXFinal3.Par}
open QPBXTCLink

/-- **The rule-2 assembly at any `q` carrying `(c_O, c_B, c_W) = (20000, 50000, 70000)`** (since
the 2026-12-08 re-pin these are qStar's values: `(QUConst.condQ_qStar P).flow_eq`). Open inputs:
CONJ-SUM-2 at `Kc ≤ 2405.625`, BITS-RUN-F at `Kf ≤ 24924.5`, LAB-RUN-F2 at `Kw ≤ 35000`, SEL-CERT. -/
theorem bx_Q2_cand (hq : q.cO = 20000 ∧ q.cB = 50000 ∧ q.cW = 70000) {Kc Kf Kw : ℝ}
    (hKc : Kc ≤ 19245 / 8) (hKf : Kf ≤ 49849 / 2) (hKw : Kw ≤ 35000)
    (hCS : ∀ γ, (QXFinal3.F3 P q).InRange γ → ConjSum2Stmt (YRuleF3CO (P := P) (q := q) γ) Kc)
    (hBR : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      QPBXEncF.BitsRunFStmt (YRuleF3CO (P := P) (q := q) γ) Kf)
    (hLR : ∀ γ, (QXFinal3.F3 P q).InRange γ → LabRunStmtF2 (YRuleF3CO (P := P) (q := q) γ) Kw)
    (hS : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      QPBXTCSel.SelCertStmt (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3))
        (QXFinal3.T3 P q) QPBXY.kT) :
    ∀ γ, (QXFinal3.F3 P q).InRange γ →
      QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := consts_ok hKc hKf hKw
  obtain ⟨hO, hB, hW⟩ := hq
  refine bx_open_Q2_cp (P := P) (q := q) ?_ ?_ ?_ ?_ ?_ hCS hBR hLR hS
  · rw [hO, hB, hW]; exact ⟨h2, h3, h4⟩
  · rw [hO, hB, hW]; exact h1
  · rw [hO]; exact h5
  · rw [hB]; exact h6
  · rw [hW]; exact h7

end Cand

end QPBXEncGNow
