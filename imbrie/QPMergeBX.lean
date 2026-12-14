import imbrie.QPGateCAsm
import imbrie.QPBXEncGNowB
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPBXTermsCAsm
import imbrie.QPBXEncG
import imbrie.QPBXEncGRec
import imbrie.QPBXEncGRun
import imbrie.QPBXEncGAsm
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTCLinkFin

/-! # QPMergeBX · the merged Type II bottom: rule-2 code, route (C), general `q`

Round 1 of `QA_ROADMAP.md`, item A0. Log: `QP_MERGE_log.md`. New file; no existing file edited.

`QPGateCAsm.bx_open_QG` (route (C): `BXTheoremG` on `D_c^{gap}`) copied over the rule-2 code `toLExpF2`
(`QPBXEncG*`), with the rule-2 run statements of `QPBXEncGNowB.bx_Q2_candG`:

* §1 at a rule: `bx_of_yruleF2G` (`BXTheoremG` from the pieces over `toLExpF2`), `drF2_of_drG` (DR on
  `D_c^{gap}` transfers from `toLExpC` to `toLExpF2`, via `keptRows_perm_F2`; no hypothesis).
* §2 statements that read a rule only through its cut: `portRun2_ofCut`, `bitsRunG_ofCut`;
  and **`LabRunAllF2 cut Kw`**: LAB-RUN-F2 at EVERY rule with the cut `cut`, i.e. for every
  keep selection (`QP_BXF_log.md` §3: a proof for one rule's keep selection does not transfer).
* §3 at `F3 P q`, `q` general: **`bxG2_open`**: `BXTheoremG (T3 P q) (F3 P q) γ (cBX q)` from CONJ-SUM-2 at
  `Kc`, BITS-RUN-G at `Kf` (both at `YRuleF3CO`, they read the cut only), `LabRunAllF2` at `Kw`, SEL-CERT on
  `D_c^{gap}`, and the conditions on `q`'s count constants: `0 ≤ c_O, c_B, c_W`, the ASM row, and the
  three thresholds `755 + 8 Kc ≤ c_O`, `2 Kf + 151 ≤ c_B`, `2 Kw ≤ c_W` (`Ko = 151` from OPS-RUN, proved;
  `Kp = 151/4 + Kc` from `portRun2_F3O_of_cp`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover
open QPBXTC QPBXEncG QPBXEncGRec QPBXEncGRun QPBXEncGAsm QPBXEncGNowB

namespace QPMerge

open QPGateC QPBXTCStop

/-! ## 1. The pieces over `toLExpF2` on `D_c^{gap}` -/

section Pieces
variable {F : RuleFam} {γ : ℝ}

/-- **`BXTheoremG` at a rule, over the rule-2 code** (`QPGateC.bx_of_yruleFG` with `toLExpF2`). -/
theorem bx_of_yruleF2G {T2 : T2Par} {c : QPBX.Consts} (Y : YRuleC F γ) (hW : FiberBC (toLExpF2 Y) c)
    (hF : FlowBC (toLExpF2 Y) c) (hR : RowsBC (toLExpF2 Y)) (hD : DRBCG T2 (toLExpF2 Y))
    (hn : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → 1 ≤ grade F γ ω L j i)
    (hc0 : 0 ≤ c.cO ∧ 0 ≤ c.cB ∧ 0 ≤ c.cW)
    (hc : (20 * c.cO + 2 * c.cB + 3 * c.cW + 1) * Real.log 2 ≤ c.Cbx)
    (hCE : 0 ≤ c.CE) (hV : 0 ≤ c.V) : BXTheoremG T2 F γ c :=
  bx_of_piecesCG (X := toLExpF2 Y) (fun L ω j i t => sumBC_yrule Y L ω j i t) hW
    (countBC_of_code QPBXM4C.hCodeCount hF
      (fun L ω j i t => ⟨pivRC Y L ω j i t, fun _ => rfl⟩)
      (fun _ _ _ _ _ _ => wordFlow_toTermF2 _ _ _ _ _ _) hn hc0 hc)
    hR (pivBC_F2 T2 Y) hD hF hCE hV

/-- **DR on `D_c^{gap}` at the rule-2 code** from DR on `D_c^{gap}` at the reference code (DR-PERM on
`D_c^{gap}` is proved, `QPGateC.drPermG`; REC-F2 is proved). -/
theorem drF2_of_drG {T2 : T2Par} {Y : YRuleC F γ} (h : DRStmtCG T2 Y) : DRBCG T2 (toLExpF2 Y) := by
  intro L ω j i t hf τ hτ
  have h0 := h L ω j i t hf τ hτ
  set T := (toLExpC Y).code L ω j i t τ
  set T' := (toLExpF2 Y).code L ω j i t τ
  refine drPermG T2 F γ L _ _ (toClass (QPBX.recSt F γ L ω j i T))
    (toClass (QPBX.recSt F γ L ω j i T')) ?_ ?_ ?_ ?_ h0
  · show (QPBX.recSt F γ L ω j i T).mask = (QPBX.recSt F γ L ω j i T').mask
    rw [QUBxRowsRef.recSt_mask, QUBxRowsRef.recSt_mask]
  · show (QPBX.recSt F γ L ω j i T).hist = (QPBX.recSt F γ L ω j i T').hist
    rw [QUBxRowsRef.recSt_hist, QUBxRowsRef.recSt_hist]
  · show (QPBX.recSt F γ L ω j i T).piv = (QPBX.recSt F γ L ω j i T').piv
    rw [QUBxRowsRef.recSt_piv, QUBxRowsRef.recSt_piv]
    rfl
  · exact (keptRows_perm_F2 Y hτ).symm

end Pieces

/-! ## 2. Cut-only statements, and LAB-RUN for every keep selection -/

section Cut
variable {F : RuleFam} {γ : ℝ} {Y Y' : YRuleC F γ}

theorem portRun2_ofCut (h : Y'.cut = Y.cut) {Kp : ℝ} (hP : PortRunStmt2 Y Kp) :
    PortRunStmt2 Y' Kp := by
  intro L ω j i t hf τ hτ
  rw [ltsC_F2, QPBXF.ltsC_ofCut h] at hτ
  exact hP L ω j i t hf τ hτ

theorem bitsRunG_ofCut (h : Y'.cut = Y.cut) {Kf : ℝ} (hB : BitsRunGStmt Y Kf) :
    BitsRunGStmt Y' Kf := by
  intro L ω j i t hf τ hτ
  rw [ltsC_F2, QPBXF.ltsC_ofCut h] at hτ
  exact hB L ω j i t hf τ hτ

variable (F γ)

/-- **LAB-RUN-F2 for every keep selection** (open): at every rule `Y` with the cut `cut`, whatever its keep
selection and pivot rule, `labF2 ≤ K_w n` on every surviving term. The route-(C) rule `YRuleF3COG` chooses
its keep selection by `Classical.choose` among the `SelOKCG` selections, so LAB-RUN must be proved for
all of them (`QP_BXF_log.md` §3). -/
def LabRunAllF2 (cut : CutFam F γ) (Kw : ℝ) : Prop :=
  ∀ Y : YRuleC F γ, Y.cut = cut → LabRunStmtF2 Y Kw

variable {F γ}

end Cut

/-! ## 3. At `F3 P q`, `q` general -/

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}
open QPBXTCLink QPBXTCStop

/-- **`BXTheoremG` over the rule-2 code at the route-(C) rule, for a general `q`.** Open: CONJ-SUM-2 at
`Kc`, BITS-RUN-G at `Kf` (at `YRuleF3CO`; cut only), LAB-RUN-F2 for every keep selection at the cut
`cutYO` (`LabRunAllF2`), SEL-CERT on `D_c^{gap}`; the conditions on `q`: nonnegativity, the ASM row, and
the thresholds `755 + 8 Kc ≤ c_O`, `2 Kf + 151 ≤ c_B`, `2 Kw ≤ c_W`. Proved: STRUCT, WEIGHT0, KEPT-F2,
FIBER-LEN-F2, OPS-RUN (`Ko = 151`), OPS-CF2, BITS-CF2-G, REC-F2, ROWS-ALL, DR-PERM on `D_c^{gap}`, PIV,
TREE-LINK. -/
theorem bxG2_open {Kc Kf Kw : ℝ}
    (hc0 : 0 ≤ q.cO ∧ 0 ≤ q.cB ∧ 0 ≤ q.cW)
    (hc : (20 * q.cO + 2 * q.cB + 3 * q.cW + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2)
    (hKc : 755 + 8 * Kc ≤ q.cO) (hKf : 2 * Kf + 151 ≤ q.cB) (hKw : 2 * Kw ≤ q.cW)
    (hCS : ∀ γ, (QXFinal3.F3 P q).InRange γ → ConjSum2Stmt (YRuleF3CO (P := P) (q := q) γ) Kc)
    (hBR : ∀ γ, (QXFinal3.F3 P q).InRange γ → BitsRunGStmt (YRuleF3CO (P := P) (q := q) γ) Kf)
    (hLR : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      LabRunAllF2 (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3)) Kw)
    (hSG : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      SelCertGStmt (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3)) (QXFinal3.T3 P q) QPBXY.kT) :
    ∀ γ, (QXFinal3.F3 P q).InRange γ →
      BXTheoremG (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q) := by
  intro γ hγ
  have hε := QXFinal.eps_X hγ
  have hSp := QPBXTCCresFin.spine_F3 hγ
  have hCo := QPBXTCCresFin.coinc_F3 hγ (2 / 3)
  have hfib : FiberBC (toLExpF2 (YRuleF3COG (P := P) (q := q) γ)) (QXFinal3.cBX q) :=
    fiber_of_splitF2 QPBXTCStruct.Kst_nonneg (QPBXTCStruct.struct_rule P q γ hγ _)
      (keptF2_of_kept (kept_F3OG hγ))
      (QPBXF.weight0_ofCut (yRuleF3COG_cut γ)
        (QPBXTCWeightCore.weight0_F3O γ hγ hSp hCo QPBXTCWeightEq.wNEq
          (QPBXTCWeightLeaf.resOneCell_F3 hγ) (QPBXTCWeightLeaf.prefixSharp_F3 hγ)))
      (fiberLenF2 _)
      (budget_YRuleYCxG _ _ _ _ _ (by show (0 : ℝ) ≤ QPConstEx.CET2; norm_num [QPConstEx.CET2])
        (by show (0 : ℝ) ≤ QPConstEx.VT2; norm_num [QPConstEx.VT2]))
      (by
        have hCw : (1 / 8 + 1 / 40) * Real.log (8 * QPBXTCStruct.Kst) + 1 ≤ QPConstEx.CT2 / 2 :=
          QPBXTCWeightCore.cw_le_16.trans (by norm_num [QPConstEx.CT2])
        rw [add_zero]; exact hCw)
      QPBXY.rho_row hε.1 hε.2
      (QPConstEx.τT_pos _) (QPConstEx.τT_le_one _) QPConstEx.κT_pos.le
  have hflow : FlowBC (toLExpF2 (YRuleF3COG (P := P) (q := q) γ)) (QXFinal3.cBX q) := by
    refine flowStmt_of_partsF2G (Ko := 151) (Kp := 151 / 4 + Kc)
      (QPBXF.opsRun_ofCut (yRuleF3COG_cut γ) (QPBXRun.opsRun_F3O_K γ hγ hSp hCo le_rfl))
      (portRun2_ofCut (yRuleF3COG_cut γ) (portRun2_F3O_of_cp γ hγ hSp hCo (hCS γ hγ) le_rfl))
      (bitsRunG_ofCut (yRuleF3COG_cut γ) (hBR γ hγ)) (hLR γ hγ _ rfl) ?_ ?_ ?_
    · show 3 * 151 + 8 * (151 / 4 + Kc) ≤ q.cO
      linarith
    · show 2 * Kf + 151 ≤ q.cB
      exact hKf
    · show 2 * Kw ≤ q.cW
      exact hKw
  have hsel := rows_dr_of_selCxG _ _ _ _ _
    (sel_of_splitCxG _ _ _ _ _ (rowsAll_F3O γ hγ) (drSel_F3OG hγ hSp hCo (hSG γ hγ)))
  refine bx_of_yruleF2G (YRuleF3COG (P := P) (q := q) γ) hfib hflow (rowsF2_of_rows hsel.1)
    (drF2_of_drG hsel.2) (QPBXW3.grade_one_F3 hγ) hc0 hc ?_ ?_
  · show (0 : ℝ) ≤ QPConstEx.CET2
    norm_num [QPConstEx.CET2]
  · show (0 : ℝ) ≤ QPConstEx.VT2
    norm_num [QPConstEx.VT2]

end F3

end QPMerge
