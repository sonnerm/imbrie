import imbrie.QPBXEncGNow
import imbrie.QPBXEncGBits
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXRec
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsC
import imbrie.QPBXEncG
import imbrie.QPBXEncGOps
import imbrie.QPBXEncGRec
import imbrie.QPBXEncGRun
import imbrie.QPBXEncGAsm
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTCLinkFin
import imbrie.QPBXTCStopRule

/-! # QPBXEncGNowB · the rule-2 assembly with the rule-2 bits functional `bitsG`

Round of 2026-12-08; log `QP_ENCG_log.md`. No existing file is edited.

`QPBXEncGNow.bx_Q2_cand` takes BITS-RUN-F for the rule-1 functional `QPBXEncF.bitsF`, whose `conj`
term counts runs meeting the global `U` (quadratic-prone). Here the same assembly with
`BitsRunGStmt` for `QPBXEncGBits.bitsG` (each `conj` node prices only the runs meeting its own
reach): `flowStmt_of_partsF2G`, `bx_F3_Q2_flow` (bx from FLOW), `bx_Q2_candG`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cover QPT2Code QPBXT
open QPBXTC CLEx QPBXEncG QPBXEncGOps QPBXEncGRec QPBXEncGRun QPBXEncGAsm QPBXEncGBits

namespace QPBXEncGNowB

section Asm
variable {F : RuleFam} {γ : ℝ}

/-- **BITS-RUN-G** (open): the rule-2 guide-free bits of one pass are `≤ K_f n`. -/
def BitsRunGStmt (Y : YRuleC F γ) (Kf : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpF2 Y) L ω j i t,
        (bitsG (QPBXEncF.usubF (toL τ)) (toL τ) (CD.lo (key F γ ω L j i) + 1) : ℝ) ≤
          Kf * grade F γ ω L j i

/-- **FLOW at the rule-2 code with BITS-RUN-G.** -/
theorem flowStmt_of_partsF2G {Y : YRuleC F γ} {c : QPBX.Consts} {Ko Kp Kf Kw : ℝ}
    (hOR : OpsRunStmtC Y Ko) (hPR : PortRunStmt2 Y Kp)
    (hBR : BitsRunGStmt Y Kf) (hLR : LabRunStmtF2 Y Kw)
    (hKo : 3 * Ko + 8 * Kp ≤ c.cO) (hKb : 2 * Kf + Ko ≤ c.cB) (hKw : 2 * Kw ≤ c.cW) :
    FlowBC (toLExpF2 Y) c := by
  intro L ω j i t hf τ hτ
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  have h2 := hOR L ω j i t hf τ (mem_ltsC hτ)
  have h2' : (4 : ℝ) + (QPBXFlow.opsB (toL τ) : ℝ) ≤ Ko * grade F γ ω L j i := by
    exact_mod_cast h2
  refine ⟨?_, ?_, ?_⟩
  · have h1 := opsCF2 L (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => Y.keep L ω j i t τ σ) (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)
    have h1' : ((QPT2Code.compile ((toLExpF2 Y).code L ω j i t τ).flow).length : ℝ) ≤
        4 + 3 * (QPBXFlow.opsB (toL τ) : ℝ) + 8 * (portF2 (toL τ) : ℝ) := by
      exact_mod_cast h1
    have h3 := hPR L ω j i t hf τ hτ
    nlinarith
  · have h1 := bitsCF2G L (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => Y.keep L ω j i t τ σ) (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)
    have h3 := hBR L ω j i t hf τ hτ
    have h1' : ((((QPT2Code.compile ((toLExpF2 Y).code L ω j i t τ).flow).map fbits).sum : ℕ) : ℝ) ≤
        2 * (bitsG (QPBXEncF.usubF (toL τ)) (toL τ) (CD.lo (key F γ ω L j i) + 1) : ℝ) +
          (QPBXFlow.opsB (toL τ) : ℝ) := by
      exact_mod_cast h1
    nlinarith
  · have h1 := win_toTermF2 (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => Y.keep L ω j i t τ σ) (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)
    have h3 := hLR L ω j i t hf τ hτ
    have h1' : ((((QPT2Code.compile ((toLExpF2 Y).code L ω j i t τ).flow).map wlen).sum : ℕ) : ℝ) =
        2 * (labF2 (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ)
          (CD.lo (key F γ ω L j i) + 1) (toL τ) : ℝ) := by exact_mod_cast h1
    nlinarith

end Asm

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}
open QPBXTCLink QPBXTCStop

/-- **`bx` over `toTermF2` at `F3` from FLOW** (all other pieces proved or SEL-CERT). -/
theorem bx_F3_Q2_flow
    (hflow : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      FlowBC (toLExpF2 (YRuleF3CO (P := P) (q := q) γ)) (QXFinal3.cBX q))
    (hc0 : 0 ≤ q.cO ∧ 0 ≤ q.cB ∧ 0 ≤ q.cW)
    (hc : (20 * q.cO + 2 * q.cB + 3 * q.cW + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2)
    (hS : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      QPBXTCSel.SelCertStmt (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3))
        (QXFinal3.T3 P q) QPBXY.kT) :
    ∀ γ, (QXFinal3.F3 P q).InRange γ →
      QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q) := by
  intro γ hγ
  have hε := QXFinal.eps_X hγ
  have hfib : FiberBC (toLExpF2 (YRuleF3CO (P := P) (q := q) γ)) (QXFinal3.cBX q) :=
    fiber_of_splitF2 QPBXTCStruct.Kst_nonneg (QPBXTCStruct.struct_rule P q γ hγ _)
      (keptF2_of_kept (kept_F3O hγ))
      (QPBXTCWeightCore.weight0_F3O γ hγ (QPBXTCCresFin.spine_F3 hγ)
        (QPBXTCCresFin.coinc_F3 hγ _) QPBXTCWeightEq.wNEq
        (QPBXTCWeightLeaf.resOneCell_F3 hγ) (QPBXTCWeightLeaf.prefixSharp_F3 hγ))
      (fiberLenF2 _)
      (budget_YRuleYCx _ _ _ _ _ (by show (0 : ℝ) ≤ QPConstEx.CET2; norm_num [QPConstEx.CET2])
        (by show (0 : ℝ) ≤ QPConstEx.VT2; norm_num [QPConstEx.VT2]))
      (by
        have hCw : (1 / 8 + 1 / 40) * Real.log (8 * QPBXTCStruct.Kst) + 1 ≤ QPConstEx.CT2 / 2 :=
          QPBXTCWeightCore.cw_le_16.trans (by norm_num [QPConstEx.CT2])
        rw [add_zero]; exact hCw)
      QPBXY.rho_row hε.1 hε.2
      (QPConstEx.τT_pos _) (QPConstEx.τT_le_one _) QPConstEx.κT_pos.le
  have hD := QUFinO.drSel_F3O hγ (QPBXTCCresFin.spine_F3 hγ) (QPBXTCCresFin.coinc_F3 hγ _) (hS γ hγ)
  have hsel := rows_dr_of_selCx _ _ _ _ _ (sel_of_splitCx _ _ _ _ _ (rowsAll_F3O γ hγ) hD)
  refine bx_of_yruleF2 (YRuleF3CO (P := P) (q := q) γ) hfib (hflow γ hγ) (rowsF2_of_rows hsel.1)
    (drF2_of_dr QPBXLabDR.drPerm hsel.2) (QPBXW3.grade_one_F3 hγ) hc0 hc ?_ ?_
  · show (0 : ℝ) ≤ QPConstEx.CET2
    norm_num [QPConstEx.CET2]
  · show (0 : ℝ) ≤ QPConstEx.VT2
    norm_num [QPConstEx.VT2]

/-- **The rule-2 assembly with `bitsG`, at any `q` carrying `(20000, 50000, 70000)`.** Open:
CONJ-SUM-2 at `Kc ≤ 2405.625`, BITS-RUN-G at `Kf ≤ 24924.5`, LAB-RUN-F2 at `Kw ≤ 35000`,
SEL-CERT. -/
theorem bx_Q2_candG (hq : q.cO = 20000 ∧ q.cB = 50000 ∧ q.cW = 70000) {Kc Kf Kw : ℝ}
    (hKc : Kc ≤ 19245 / 8) (hKf : Kf ≤ 49849 / 2) (hKw : Kw ≤ 35000)
    (hCS : ∀ γ, (QXFinal3.F3 P q).InRange γ → ConjSum2Stmt (YRuleF3CO (P := P) (q := q) γ) Kc)
    (hBR : ∀ γ, (QXFinal3.F3 P q).InRange γ → BitsRunGStmt (YRuleF3CO (P := P) (q := q) γ) Kf)
    (hLR : ∀ γ, (QXFinal3.F3 P q).InRange γ → LabRunStmtF2 (YRuleF3CO (P := P) (q := q) γ) Kw)
    (hS : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      QPBXTCSel.SelCertStmt (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3))
        (QXFinal3.T3 P q) QPBXY.kT) :
    ∀ γ, (QXFinal3.F3 P q).InRange γ →
      QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := QPBXEncGNow.consts_ok hKc hKf hKw
  obtain ⟨hO, hB, hW⟩ := hq
  refine bx_F3_Q2_flow (P := P) (q := q) (fun γ hγ => ?_) ?_ ?_ hS
  · refine flowStmt_of_partsF2G (Ko := 151) (Kp := 151 / 4 + Kc)
      (QPBXRun.opsRun_F3O_K γ hγ (QPBXTCCresFin.spine_F3 hγ) (QPBXTCCresFin.coinc_F3 hγ _) le_rfl)
      (portRun2_F3O_of_cp γ hγ (QPBXTCCresFin.spine_F3 hγ) (QPBXTCCresFin.coinc_F3 hγ _)
        (hCS γ hγ) le_rfl) (hBR γ hγ) (hLR γ hγ) ?_ ?_ ?_
    · show 3 * 151 + 8 * (151 / 4 + Kc) ≤ q.cO
      rw [hO]; linarith
    · show 2 * Kf + 151 ≤ q.cB
      rw [hB]; exact h6
    · show 2 * Kw ≤ q.cW
      rw [hW]; exact h7
  · rw [hO, hB, hW]; exact ⟨h2, h3, h4⟩
  · rw [hO, hB, hW]; exact h1

end F3

end QPBXEncGNowB
