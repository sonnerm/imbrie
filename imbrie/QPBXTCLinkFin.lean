import imbrie.QPBXTCLinkF3
import imbrie.QPBXTCStopTransfer
import imbrie.QPBXTermsCAsm

/-! # QPBXTCLinkFin · the field `bx` at the occurrence-matched cut `cutYO` (package C5 TREE-LINK)

Round QA (2026-12-08), package **C5 TREE-LINK**; log `QP_TCLINK_log.md`.

If the assembly switches from `cutYG` to `QPBXTCLink.cutYO` (see `QPBXTCLinkF3`: TREE-LINK at
`cutYG` is reduced to a residual expected false, at `cutYO` only to full-note coincidences), this is
`QPBXTCStop.bx_F3_CG` at `YRuleF3CO`, with KEPT (`QPBXTCKept.kept`, every rule) and ROWS-ALL
(`QPBXTCStop.rowsAll_every_of_legal`, every cut) transferred verbatim. The proofs are those of
`QPBXTCStop.fiber_F3_of_splitCG`, `bx_F3_CG`, `kept_F3G`, `rowsAll_F3G` with the rule replaced. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel QPBXTC QPBXTCStop

namespace QPBXTCLink

variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- **KEPT at `YRuleF3CO`.** -/
theorem kept_F3O {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) : KeptStmtC (YRuleF3CO (P := P) (q := q) γ) :=
  QPBXTCKept.kept (fun ω L t g => QUWt.window_F3 hγ ω L t g) (QXFinal.eps_X hγ).1
    (QPConstEx.τT_pos _) _

/-- **ROWS-ALL at `cutYO`.** -/
theorem rowsAll_F3O (γ : ℝ) (hγ : (QXFinal3.F3 P q).InRange γ) :
    RowsAllStmtCx (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3)) :=
  rowsAllCx_of_every _ _ _
    (rowsAll_every_of_legal (QXFinal.legal_X P.densityBound hγ) (QUTreeF3.s_le_F3 P q γ))

/-- **FIBER at `YRuleF3CO`** from STRUCT, KEPT, WEIGHT and FIBERSYM (budget proved). -/
theorem fiber_F3_of_splitCO {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) {K Cw ρw : ℝ}
    (hK0 : 0 ≤ K) (hS : StructStmtC (YRuleF3CO (P := P) (q := q) γ) K)
    (hK : KeptStmtC (YRuleF3CO (P := P) (q := q) γ))
    (hW : WeightStmtC (YRuleF3CO (P := P) (q := q) γ) K Cw ρw)
    (hF : FiberSymStmtC (YRuleF3CO (P := P) (q := q) γ))
    (hCw : Cw ≤ QPConstEx.CT2 / 2) (hρ : ρw ≤ QPConstEx.ρT2) :
    FiberStmtC (YRuleF3CO (P := P) (q := q) γ) (QXFinal3.cBX q) := by
  have hε := QXFinal.eps_X hγ
  refine fiber_of_splitC hK0 hS hK hW hF
    (budget_YRuleYCx _ _ _ _ _ (by show (0 : ℝ) ≤ QPConstEx.CET2; norm_num [QPConstEx.CET2])
      (by show (0 : ℝ) ≤ QPConstEx.VT2; norm_num [QPConstEx.VT2])) hCw hρ hε.1 hε.2 ?_ ?_ ?_
  · exact QPConstEx.τT_pos _
  · exact QPConstEx.τT_le_one _
  · exact QPConstEx.κT_pos.le

/-- **`Remaining3.bx` at `YRuleF3CO`** (`bx_F3_CG` with the cut `cutYO`). -/
theorem bx_F3_CO
    (hW : ∀ γ, (QXFinal3.F3 P q).InRange γ → ∃ K Cw ρw : ℝ, 0 ≤ K ∧
      Cw ≤ QPConstEx.CT2 / 2 ∧ ρw ≤ QPConstEx.ρT2 ∧ StructStmtC (YRuleF3CO (P := P) (q := q) γ) K ∧
      WeightStmtC (YRuleF3CO (P := P) (q := q) γ) K Cw ρw ∧
      FiberSymStmtC (YRuleF3CO (P := P) (q := q) γ))
    (hO : QPBXFlow.OpsCStmt) (hB : QPBXFlow.BitsCStmt)
    (hRun : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      OpsRunStmtC (YRuleF3CO (P := P) (q := q) γ) 2000 ∧
        BitsRunStmtC (YRuleF3CO (P := P) (q := q) γ) 50000 ∧
        LabRunStmtC (YRuleF3CO (P := P) (q := q) γ) 35000)
    (hD : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      DRSelStmtCx (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3)) (QXFinal3.T3 P q)
        (QXFinal3.cBX q))
    (hq : q.cO = 20000 ∧ q.cB = 50000 ∧ q.cW = 70000) :
    ∀ γ, (QXFinal3.F3 P q).InRange γ →
      QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q) := by
  have hc0 : 0 ≤ q.cO ∧ 0 ≤ q.cB ∧ 0 ≤ q.cW := by
    rw [hq.1, hq.2.1, hq.2.2]; norm_num
  have hc : (20 * q.cO + 2 * q.cB + 3 * q.cW + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2 := by
    rw [hq.1, hq.2.1, hq.2.2]; exact QPBXFlow.row_new
  refine bx_F3_of_piecesC (fun γ => YRuleF3CO (P := P) (q := q) γ) ?_ ?_ ?_ ?_ hc0 hc
  · intro γ hγ
    obtain ⟨K, Cw, ρw, hK0, hCw, hρ, h1, h3, h4⟩ := hW γ hγ
    exact fiber_F3_of_splitCO hγ hK0 h1 (kept_F3O hγ) h3 h4 hCw hρ
  · intro γ hγ
    obtain ⟨h1, h2, h3⟩ := hRun γ hγ
    exact flowStmt_of_partsC hO hB h1 h2 h3 (by show (2000 : ℝ) ≤ q.cO; rw [hq.1]; norm_num)
      (by show (50000 : ℝ) ≤ q.cB; rw [hq.2.1]) (by show 2 * (35000 : ℝ) ≤ q.cW; rw [hq.2.2]; norm_num)
  · intro γ hγ
    exact (rows_dr_of_selCx _ _ _ _ _ (sel_of_splitCx _ _ _ _ _ (rowsAll_F3O γ hγ) (hD γ hγ))).1
  · intro γ hγ
    exact (rows_dr_of_selCx _ _ _ _ _ (sel_of_splitCx _ _ _ _ _ (rowsAll_F3O γ hγ) (hD γ hγ))).2

end QPBXTCLink

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPBXTCLink
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par}

theorem rowsAll_F3Og (γ : ℝ) (hγ : (QXFinal3.F3g Crec P q).InRange γ) :
    RowsAllStmtCx (QXFinal3.F3g Crec P q) γ (cutYO (QXFinal3.F3g Crec P q) γ (2 / 3)) :=
  rowsAllCx_of_every _ _ _
    (rowsAll_every_of_legal (QXFinal.legal_X P.densityBound hγ) (QUTreeF3.s_le_F3g (Crec := Crec) P q γ))

end QPBXTCLink
