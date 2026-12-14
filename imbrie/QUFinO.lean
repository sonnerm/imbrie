import imbrie.QPBXTCSel
import imbrie.QPBXTCLinkFin
import imbrie.QPBXTCFiber
import imbrie.QUFin
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsCRun
import imbrie.QPBXTCStopRule
import imbrie.QUCovWeight
import imbrie.QXFinal3

/-! # QUFinO · the final assembly at the occurrence-matched rule `YRuleF3CO`, kept-row route (worker QUFinO)

Round of 2026-12-07 20:00 (follow-up of QUFinR), item 4. Log: `QU_FINO_log.md`.

Upstream (`QP_WTFEAS_log.md`, `handoff.md` last section) found that capped shells are real and `bud` is
false at deep principals, so the no-cap route (`QUFinR.RemainingNowR`, equivalent there to "no capped shell")
is unsatisfiable on paper. This is the assembly on the KEPT-ROW route at upstream's recommended rule
`QPBXTCLink.YRuleF3CO` (cut `cutYO`), at `QUConst.qStar`, family `F3 P qStar`.

**Type II (`bx`)** through `QPBXTCLink.bx_F3_CO`, every proved piece used: STRUCT
(`QPBXTCStruct.struct_rule`, constant `Kst`), FIBERSYM (`QPBXTCFiber.fiberSym`), KEPT (`kept_F3O`) and ROWS-ALL
(`rowsAll_F3O`, both inside `bx_F3_CO`), OPS-C, BITS-C (`QPBXFlowOps.opsC`, `QPBXFlowBits.bitsC`), the flow
constants (`QUConst.condQ_qStar.flow_eq`); TREE-LINK at `cutYO` from `SpineStmt` + `CoincStmt`
(`QPBXTCLink.treeLink_F3O_of`); DR-SEL at `cutYO` from TREE-LINK and `SelCertStmt` (`drSel_F3O` below: the
reduction `QPBXTCSel.drSel_of_pieces`, stated upstream at `cutYG` only, re-proved for every cut family,
`drSel_of_piecesx`, by the same proof). Open fields: WEIGHT (at `Kst`), OPS-RUN, BITS-RUN, LAB-RUN (at
`YRuleF3CO`), `SpineStmt`, `CoincStmt`, `SelCertStmt` (at `cutYO`).

**Type II locality (`t2_rl`)**: ONE abstract group `T2` with a bridge to `QPRLT2.RLT2Hyp` (`T2Loc` and QULb's
`T2LocR` are false at a capped shell, QULg; worker QULn restates it).
**Type I (`prin`, `gate`)**: ONE abstract group `T1` with a bridge to the two consumers (QULm restates it).
**`dr`**: `ext`, `late_free`, `late_core` (`QUFin.dr_now`). `iso`, `meas` proved.

* `RemainingNowOG P T1 T2`, **`qaStatement_of_remainingNowOG`** (two bridges: the swap points);
* `RemainingNowO P := RemainingNowOG P (T1Cons P) (T2Cons P)`, **`qaStatement_of_remainingNowO`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPT2Cat QPT2Cover QPBXT QPBXTC QPBXTCStop

namespace QUFinO

open CLEx QUCovWeight QPBXTCSel

/-! ## 1. DR-SEL's reduction for every cut family (the proofs of `QPBXTCSel` §§4–6) -/

section Nodes
variable {F : RuleFam} {γ θ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
  {t : ShellIx (St F γ ω L j).aIdx}

/-- **A term of any cut has at most `gens + 1` exposed nodes under TREE-LINK at that cut**
(`QPBXTCSel.nodes_le_of_TL`, stated there for `cutYG`). -/
theorem nodes_le_of_TLx {cut : CutFam F γ}
    (h : TL (QPBXY.rootT F γ L ω j i) (cut L ω j i t) (QPBXY.StopAt F γ θ L ω j i) []
      ((texCAt F γ ω L j).ord i))
    (plusAt : ℕ → Config L) (val : KRow → ℝ) :
    ∀ τ ∈ ltYCx F γ cut L ω j i t,
      (shellRows plusAt val (toL τ)).length ≤ (QPBXY.rootT F γ L ω j i).gens + 1 := by
  intro τ hτ
  rw [length_shellRows_labelingsC plusAt val _ _ τ hτ]
  have h0 := nSh_le_of_TL h (y := QPBXY.rootT F γ L ω j i) rfl
  unfold texShellAtC rootC
  simp only [nSh, Finset.sum_const_zero, add_zero]
  omega

/-- **The copies of a term of any cut number at most `3 (gens + 1)`** under TREE-LINK at that cut. -/
theorem copies_len_le_of_TLx {cut : CutFam F γ}
    (h : TL (QPBXY.rootT F γ L ω j i) (cut L ω j i t) (QPBXY.StopAt F γ θ L ω j i) []
      ((texCAt F γ ω L j).ord i))
    (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → Bool)
    (τ : CLEx L) (hτ : τ ∈ ltYCx F γ cut L ω j i t) :
    (copiesOf plusAt val keep (toL τ)).length ≤ 3 * ((QPBXY.rootT F γ L ω j i).gens + 1) := by
  unfold copiesOf
  rw [length_nodeCopies]
  refine (sum_length_le_three _ (rows_le_three F γ ω L _ j i t plusAt val τ hτ)).trans ?_
  exact Nat.mul_le_mul_left 3 (nodes_le_of_TLx h plusAt val τ hτ)

end Nodes

section Budget
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

/-- **The budget rows of DR-SEL at `F3`, any cut family**: under TREE-LINK at the shell, a selection
whose copies carry a Y certificate has `Σ ers ≤ C_E n`, `#ers ≤ V n` (`QPBXTCSel.budget_of_ycert`,
stated there for `cutYG`; same proof). -/
theorem budget_of_ycertx (hγ : (QXFinal3.F3 P q).InRange γ) {cut : CutFam (QXFinal3.F3 P q) γ}
    {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx}
    (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t)
    (hTL : TL (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i) (cut L ω j i t)
      (QPBXY.StopAt (QXFinal3.F3 P q) γ (2 / 3) L ω j i) [] ((texCAt (QXFinal3.F3 P q) γ ω L j).ord i))
    {τ : CLEx L} (hτ : τ ∈ ltYCx (QXFinal3.F3 P q) γ cut L ω j i t)
    (keep : SInfo L → Bool)
    (Y : QUY2Erase.YCert (copiesOf (plusRun (QXFinal3.F3 P q) γ ω L)
      (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω) keep (toL τ))
      (grade (QXFinal3.F3 P q) γ ω L j i) QPBXY.kT) :
    (((ersOfC (QXFinal3.F3 P q) γ L ω keep τ).sum : ℕ) : ℝ) ≤
        (QXFinal3.cBX q).CE * grade (QXFinal3.F3 P q) γ ω L j i ∧
      ((ersOfC (QXFinal3.F3 P q) γ L ω keep τ).length : ℝ) ≤
        (QXFinal3.cBX q).V * grade (QXFinal3.F3 P q) γ ω L j i := by
  set n : ℕ := grade (QXFinal3.F3 P q) γ ω L j i
  set cs := copiesOf (plusRun (QXFinal3.F3 P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω) keep
    (toL τ)
  have he : ersOfC (QXFinal3.F3 P q) γ L ω keep τ = erasedN cs :=
    erasedOf_eq (plusRun (QXFinal3.F3 P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω) keep (toL τ)
  have hlen := copies_len_le_of_TLx hTL (plusRun (QXFinal3.F3 P q) γ ω L)
    (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω) keep τ hτ
  have hV : (cs.length : ℝ) ≤ QUY2Count.VcT * n := QUY2Count.copies_le_F3_of_len P q hγ hf hlen
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [he, (cBX_CE_V q).1, (cBX_CE_V q).2]
  refine ⟨?_, ?_⟩
  · have h1 := QUY2Erase.erased_sum_le Y hV
    have h2 : QUY2Erase.CE QPBXY.kT QUY2Count.VcT ≤ QPConstEx.CET2 :=
      (QUY2Iface.CE_mono QPBXY.kT QUY2Count.VcT_le_VT2).trans QPBXY.CE_kT_le
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hn)
  · have h1 : ((erasedN cs).length : ℝ) ≤ cs.length := by exact_mod_cast length_erasedN_le cs
    exact h1.trans (hV.trans (mul_le_mul_of_nonneg_right QUY2Count.VcT_le_VT2 hn))

/-- **DR-SEL at any cut family from TREE-LINK at that cut and SEL-CERT** (`QPBXTCSel.drSel_of_pieces`,
stated there for `cutYG`). -/
theorem drSel_of_piecesx (hγ : (QXFinal3.F3 P q).InRange γ) {cut : CutFam (QXFinal3.F3 P q) γ}
    (hTL : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
      (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx), CapFail (QXFinal3.F3 P q) γ L ω j i t →
        TL (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i) (cut L ω j i t)
          (QPBXY.StopAt (QXFinal3.F3 P q) γ (2 / 3) L ω j i) [] ((texCAt (QXFinal3.F3 P q) γ ω L j).ord i))
    (hS : SelCertStmt (QXFinal3.F3 P q) γ cut (QXFinal3.T3 P q) QPBXY.kT) :
    DRSelStmtCx (QXFinal3.F3 P q) γ cut (QXFinal3.T3 P q) (QXFinal3.cBX q) := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := hS L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, ⟨Y⟩, hdr⟩ := hpv hf τ hτ hne
  obtain ⟨h1, h2⟩ := budget_of_ycertx hγ hf (hTL L ω j i t hf) hτ keep Y
  exact ⟨keep, h1, h2, hdr⟩

/-- **DR-SEL at the occurrence-matched cut `cutYO`** from `SpineStmt`, `CoincStmt` (TREE-LINK,
`QPBXTCLink.treeLink_F3O_of`) and SEL-CERT at `cutYO`. -/
theorem drSel_F3O (hγ : (QXFinal3.F3 P q).InRange γ)
    (hSp : QPBXTCLink.SpineStmt (QXFinal3.F3 P q) γ)
    (hC : QPBXTCLink.CoincStmt (QXFinal3.F3 P q) γ (2 / 3))
    (hS : SelCertStmt (QXFinal3.F3 P q) γ (QPBXTCLink.cutYO (QXFinal3.F3 P q) γ (2 / 3))
      (QXFinal3.T3 P q) QPBXY.kT) :
    DRSelStmtCx (QXFinal3.F3 P q) γ (QPBXTCLink.cutYO (QXFinal3.F3 P q) γ (2 / 3)) (QXFinal3.T3 P q)
      (QXFinal3.cBX q) :=
  drSel_of_piecesx hγ (QPBXTCLink.treeLink_F3O_of γ hγ hSp hC) hS

end Budget

/-! ## 2. The field `bx` at `YRuleF3CO` -/

open QXFinal3

/-- **The field `bx` at `QPBXTCLink.YRuleF3CO`** (`QPBXTCLink.bx_F3_CO`): STRUCT at `Kst`, FIBERSYM, KEPT,
ROWS-ALL, OPS-C, BITS-C and the flow constants proved; TREE-LINK from `SpineStmt`, `CoincStmt`; DR-SEL from
TREE-LINK and `SelCertStmt` (`drSel_F3O`). -/
theorem bx_nowO {P : DisorderLaw}
    (hW : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∃ Cw ρw : ℝ, Cw ≤ QPConstEx.CT2 / 2 ∧
      ρw ≤ QPConstEx.ρT2 ∧
      WeightStmtC (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ) QPBXTCStruct.Kst Cw ρw)
    (hOR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      OpsRunStmtC (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ) 2000)
    (hBR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      BitsRunStmtC (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ) 50000)
    (hLR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      LabRunStmtC (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ) 35000)
    (hSp : ∀ γ, (F3 P QUConst.qStar).InRange γ → QPBXTCLink.SpineStmt (F3 P QUConst.qStar) γ)
    (hC : ∀ γ, (F3 P QUConst.qStar).InRange γ → QPBXTCLink.CoincStmt (F3 P QUConst.qStar) γ (2 / 3))
    (hS : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      SelCertStmt (F3 P QUConst.qStar) γ (QPBXTCLink.cutYO (F3 P QUConst.qStar) γ (2 / 3))
        (T3 P QUConst.qStar) QPBXY.kT) :
    ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPBX.BXTheorem (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar) :=
  QPBXTCLink.bx_F3_CO (P := P) (q := QUConst.qStar)
    (fun γ hγ => by
      obtain ⟨Cw, ρw, hCw, hρ, hW'⟩ := hW γ hγ
      exact ⟨QPBXTCStruct.Kst, Cw, ρw, QPBXTCStruct.Kst_nonneg, hCw, hρ,
        QPBXTCStruct.struct_rule P QUConst.qStar γ hγ _, hW', QPBXTCFiber.fiberSym _⟩)
    QPBXFlowOps.opsC QPBXFlowBits.bitsC
    (fun γ hγ => ⟨hOR γ hγ, hBR γ hγ, hLR γ hγ⟩)
    (fun γ hγ => drSel_F3O hγ (hSp γ hγ) (hC γ hγ) (hS γ hγ))
    (QUConst.condQ_qStar P).flow_eq

/-! ## 3. The structure and the theorem -/

/-- **The Type I group as ONE abstract hypothesis**: the consumers `prin`, `gate` of
`QXFinal3.Remaining3` at `F3 P qStar` (as `QUFin.qaStatement_of_rlFields` takes them). -/
def T1Cons (P : DisorderLaw) (γ : ℝ) : Prop :=
  QPRLK.PrinLocT1'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ ∧
    QPRLVGate.GateLocT1 (F3 P QUConst.qStar) QUConst.qStar.par1 γ

/-- **The Type II locality group as ONE abstract hypothesis**: the consumer `t2_rl` of
`QXFinal3.Remaining3` at `F3 P qStar`, `T3 P qStar`. -/
def T2Cons (P : DisorderLaw) (γ : ℝ) : Prop :=
  QPRLT2.RLT2Hyp (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ

/-- **The final input at `qStar` on the kept-row route at `YRuleF3CO`, generic in the Type I group `T1`
and the Type II locality group `T2`.** -/
structure RemainingNowOG (P : DisorderLaw) (T1 T2 : ℝ → Prop) : Prop where
  /-- root locality, Type I: the group `T1` (bridged to `prin`, `gate`) -/
  t1 : ∀ γ, (F3 P QUConst.qStar).InRange γ → T1 γ
  /-- root locality, Type II: the group `T2` (bridged to `t2_rl`) -/
  t2 : ∀ γ, (F3 P QUConst.qStar).InRange γ → T2 γ
  /-- `dr`, later clocks: M3 (`Fr'' = Fe` on `Dr''`) -/
  ext : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QPDRL.ExtLateStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ
  /-- `dr`, later clocks: free rows, one changed free pivot -/
  late_free : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QUAudDR.LateFreeExStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ
  /-- `dr`, later clocks: core rows at the explicit run constants (rate `3 ε^{(1+κ_B) m}`) -/
  late_core : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ),
    QUFin.LateCoreBoxStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (QUFin.Cs hγ) 2 QUConst.qStar.CQ
  /-- `bx`: WEIGHT (C4) at STRUCT's constant `Kst`, at `YRuleF3CO` -/
  weight : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∃ Cw ρw : ℝ, Cw ≤ QPConstEx.CT2 / 2 ∧
    ρw ≤ QPConstEx.ρT2 ∧
    WeightStmtC (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ) QPBXTCStruct.Kst Cw ρw
  /-- `bx`: OPS-RUN (C10) at `YRuleF3CO` -/
  ops_run : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    OpsRunStmtC (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ) 2000
  /-- `bx`: BITS-RUN (C11) at `YRuleF3CO` -/
  bits_run : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    BitsRunStmtC (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ) 50000
  /-- `bx`: LAB-RUN (C9) at `YRuleF3CO` (upstream's unverified risk: false at deep nesting?) -/
  lab_run : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    LabRunStmtC (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ) 35000
  /-- `bx`: TREE-LINK at `cutYO`, the spine coincidence (C5) -/
  spine : ∀ γ, (F3 P QUConst.qStar).InRange γ → QPBXTCLink.SpineStmt (F3 P QUConst.qStar) γ
  /-- `bx`: TREE-LINK at `cutYO`, the crowd-occurrence coincidence (C5) -/
  coinc : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QPBXTCLink.CoincStmt (F3 P QUConst.qStar) γ (2 / 3)
  /-- `bx`: SEL-CERT at `cutYO` (C8: Y certificate of the erased copies, DR certificate of the record) -/
  sel_cert : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    SelCertStmt (F3 P QUConst.qStar) γ (QPBXTCLink.cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (T3 P QUConst.qStar) QPBXY.kT

/-- **The headline structure**: Type I as the consumers `prin`, `gate`, Type II locality as the consumer
`t2_rl`. -/
abbrev RemainingNowO (P : DisorderLaw) : Prop := RemainingNowOG P (T1Cons P) (T2Cons P)

section Thm
variable {P : DisorderLaw} {T1 T2 : ℝ → Prop}

/-- **`QXFinal3.Remaining3 P qStar` from the structure** and the two bridges. -/
theorem toRemaining3 (hT1 : ∀ γ, (F3 P QUConst.qStar).InRange γ → T1 γ → T1Cons P γ)
    (hT2 : ∀ γ, (F3 P QUConst.qStar).InRange γ → T2 γ → T2Cons P γ) (h : RemainingNowOG P T1 T2) :
    Remaining3 P QUConst.qStar :=
  ⟨(QUConst.condQ_qStar P).S_pos,
    bx_nowO h.weight h.ops_run h.bits_run h.lab_run h.spine h.coinc h.sel_cert,
    fun γ hγ => hT2 γ hγ (h.t2 γ hγ),
    QUFin.iso_now P,
    fun γ hγ => (hT1 γ hγ (h.t1 γ hγ)).1,
    fun γ hγ => (hT1 γ hγ (h.t1 γ hγ)).2,
    QPMRStar.meas_qStar P,
    fun γ hγ => QUFin.dr_now hγ (h.ext γ hγ) (h.late_free γ hγ) (h.late_core γ hγ)⟩

end Thm

/-- **`QAStatement P` from the generic structure** (the swap points: any Type I group with a bridge to
`prin`, `gate`, any Type II locality group with a bridge to `t2_rl`). -/
theorem qaStatement_of_remainingNowOG (P : DisorderLaw) {T1 T2 : ℝ → Prop}
    (hT1 : ∀ γ, (F3 P QUConst.qStar).InRange γ → T1 γ → T1Cons P γ)
    (hT2 : ∀ γ, (F3 P QUConst.qStar).InRange γ → T2 γ → T2Cons P γ) (h : RemainingNowOG P T1 T2) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3 P (toRemaining3 hT1 hT2 h)

/-- **`QAStatement P` from `RemainingNowO P`.** -/
theorem qaStatement_of_remainingNowO (P : DisorderLaw) (h : RemainingNowO P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remainingNowOG P (fun _ _ h => h) (fun _ _ h => h) h

end QUFinO

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QUFinO
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open CLEx QUCovWeight QPBXTCSel
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

theorem budget_of_ycertxg (hγ : (QXFinal3.F3g Crec P q).InRange γ) {cut : CutFam (QXFinal3.F3g Crec P q) γ}
    {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (QXFinal3.F3g Crec P q) γ L ω j i t)
    (hTL : TL (QPBXY.rootT (QXFinal3.F3g Crec P q) γ L ω j i) (cut L ω j i t)
      (QPBXY.StopAt (QXFinal3.F3g Crec P q) γ (2 / 3) L ω j i) [] ((texCAt (QXFinal3.F3g Crec P q) γ ω L j).ord i))
    {τ : CLEx L} (hτ : τ ∈ ltYCx (QXFinal3.F3g Crec P q) γ cut L ω j i t)
    (keep : SInfo L → Bool)
    (Y : QUY2Erase.YCert (copiesOf (plusRun (QXFinal3.F3g Crec P q) γ ω L)
      (QPT2RL.actRow (QXFinal3.F3g Crec P q) γ L ω) keep (toL τ))
      (grade (QXFinal3.F3g Crec P q) γ ω L j i) (QPBXY.kTg Crec)) :
    (((ersOfC (QXFinal3.F3g Crec P q) γ L ω keep τ).sum : ℕ) : ℝ) ≤
        (QXFinal3.cBXg Crec q).CE * grade (QXFinal3.F3g Crec P q) γ ω L j i ∧
      ((ersOfC (QXFinal3.F3g Crec P q) γ L ω keep τ).length : ℝ) ≤
        (QXFinal3.cBXg Crec q).V * grade (QXFinal3.F3g Crec P q) γ ω L j i := by
  set n : ℕ := grade (QXFinal3.F3g Crec P q) γ ω L j i
  set cs := copiesOf (plusRun (QXFinal3.F3g Crec P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3g Crec P q) γ L ω) keep
    (toL τ)
  have he : ersOfC (QXFinal3.F3g Crec P q) γ L ω keep τ = erasedN cs :=
    erasedOf_eq (plusRun (QXFinal3.F3g Crec P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3g Crec P q) γ L ω) keep (toL τ)
  have hlen := copies_len_le_of_TLx hTL (plusRun (QXFinal3.F3g Crec P q) γ ω L)
    (QPT2RL.actRow (QXFinal3.F3g Crec P q) γ L ω) keep τ hτ
  have hV : (cs.length : ℝ) ≤ QUY2Count.VcT * n := QUY2Count.copies_le_F3_of_leng P q hγ hf hlen
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [he, (cBX_CE_Vg (Crec := Crec) q).1, (cBX_CE_Vg (Crec := Crec) q).2]
  refine ⟨?_, ?_⟩
  · have h1 := QUY2Erase.erased_sum_le Y hV
    have h2 : QUY2Erase.CE (QPBXY.kTg Crec) QUY2Count.VcT ≤ Crec.CE :=
      (QUY2Iface.CE_mono (QPBXY.kTg Crec) QUY2Count.VcT_le_VT2).trans (QPBXY.CE_kTg_le (Crec := Crec))
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hn)
  · have h1 : ((erasedN cs).length : ℝ) ≤ cs.length := by exact_mod_cast length_erasedN_le cs
    exact h1.trans (hV.trans (mul_le_mul_of_nonneg_right QUY2Count.VcT_le_VT2 hn))

end QUFinO
