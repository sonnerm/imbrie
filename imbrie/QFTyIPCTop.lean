import imbrie.QFTyIAudit1Top
import imbrie.QFTyIPC
import imbrie.QRGenTopKP
import imbrie.QXFinal3

/-! # QFTyIPCTop · `TypeISrcg` through the per-clock T1 induction (QA workflow, lead, round 2)

Log: `imbrie/QF_TYI_log_r2.md` §2. New file; nothing existing is edited.

The joint clock induction of Type I is run inside the T1 chain (decision D1, `QFTyIPC`): at each clock `k` the T1
premises give the tests below `k` (`TestsOfPremStmt`), these give the operator clauses up to `k` (`OpLocUpTo`,
`OpFormUpTo`), and these give the two conditional step inputs of the T1 chain, `LocPassR` and `OutR`
(`PassOutStmt`). The T1 chain (`QULi.t1RunsPos_F3_splitg`, `QUFinP.t1LocWRc_KBg`, `QULm.t1_of_T1LocWRcg`) then gives
`PrinLocT1''` and `GateLocT1`; `QPRLVGate.tests_of` gives the tests at every witness sample (`QFTyIOp.WitTestsg`,
no longer a leaf), and round 1's reductions give `OpInWg` and `OpInFLeaf`.

* `t1RunsKLp_of`: `QULr.t1RunsKLp_BAg` with `LocPassR` an input (no `LocSupp`).
* `t1_of_perClock`: `PrinLocT1'' ∧ GateLocT1` at every `γ` from the four worker statements.
* **`typeISrcg_of_perClock`**: `QRSM.TypeISrcg Crec P` from the two per-clock collar leaves (t2s), the two
  degenerate clock-0 clauses, the four worker statements of round 2 and `RadDLeaf`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QFTyIPCTop

open ImbrieModel QXFinal3

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **The operator clauses under the premises** from the tests under the premises and the clauses up to a clock. -/
theorem opUnderPrem_of {P : DisorderLaw} (hT : QFTyIPC.TestsOfPremStmt Crec P)
    (hL : QFTyIPC.OpLocUpTo Crec P) (hF : QFTyIPC.OpFormUpTo Crec P) {γ : ℝ}
    (hγ : (F3g Crec P QUConst.qStar).InRange γ) : QFTyIPC.OpUnderPrem Crec P γ := by
  intro L e r ω H μ j hW hL0 k hk hp
  have ht := hT γ hγ L e r ω H μ j hW hL0 k hk hp
  exact ⟨hL γ hγ L e r ω H μ j hW hL0 k (by omega) ht, hF γ hγ L e r ω H μ j hW hL0 k (by omega) ht⟩

/-- **`T1RunsKLp` at `(KBg, KmBg)` (`c_p = 4000`, `r0 = 0`) from `LocPassR` and `OutR`**: `QULr.t1RunsKLp_BAg` with
the local pass an input instead of `QUFinP.locPassR_F3Bg` of `LocSupp`. -/
theorem t1RunsKLp_of {P : DisorderLaw} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (hlp : QULi.LocPassR (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
      (QUFinP.KBg Crec P QUConst.qStar 4000 0) (QUFinP.KmBg Crec P QUConst.qStar 4000 0))
    (hout : QULr.OutR (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (QUFinP.KBg Crec P QUConst.qStar 4000 0)
      (QUFinP.KmBg Crec P QUConst.qStar 4000 0) (QUFinP.KgBg Crec P QUConst.qStar 4000 0)) :
    QULk.T1RunsKLp (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (QUFinP.KBg Crec P QUConst.qStar 4000 0)
      (QUFinP.KmBg Crec P QUConst.qStar 4000 0) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hT := QULi.t1RunsPos_F3_splitg P QUConst.qStar hγ
    (QULi.famOK_QULk (F3g Crec P QUConst.qStar) 0 (QULd.pF 4000) QULq.gdB)
    (fun L e r ω H μ j hW _ => QULk.w_F3gg P QUConst.qStar (by norm_num) hL 0
      (QULq.gd_le_gdBg (Crec := Crec) P QUConst.qStar γ) L e r ω H μ j hW)
    hlp (QULr.locRestR_of_postAg hγ (by norm_num) (by norm_num) (by norm_num)
      (QULr.postPassRA_of_outg hγ (by norm_num) hout))
    (QULq.rqT1_F3Bg P QUConst.qStar hγ (by norm_num) (by norm_num))
  exact ⟨hT.l, hT.iv, hT.mid⟩

/-- **T1 (`PrinLocT1''` and `GateLocT1`) at every `γ` from the per-clock statements.** -/
theorem t1_of_perClock {P : DisorderLaw} (hT : QFTyIPC.TestsOfPremStmt Crec P)
    (hL : QFTyIPC.OpLocUpTo Crec P) (hF : QFTyIPC.OpFormUpTo Crec P) (hPO : QFTyIPC.PassOutStmt Crec P) :
    ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QPRLK.PrinLocT1'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ ∧
        QPRLVGate.GateLocT1 (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ :=
  QULm.t1_of_T1LocWRcg P QUConst.qStar fun γ hγ =>
    QUFinP.t1LocWRc_KBg P QUConst.qStar hγ (by norm_num) (by norm_num) (by norm_num)
      (t1RunsKLp_of hγ (hPO γ hγ (opUnderPrem_of hT hL hF hγ)).1 (hPO γ hγ (opUnderPrem_of hT hL hF hγ)).2)

/-- **The tests at every row-witness sample (`QFTyIOp.WitTestsg`, round 1's circular leaf) from the gate.** -/
theorem witTestsg_of_gate {P : DisorderLaw}
    (hg : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QPRLVGate.GateLocT1 (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ) : QFTyIOp.WitTestsg Crec P :=
  fun γ hγ L e r ω H μ j hW _ => QPRLVGate.tests_of (hg γ hγ) L e r ω H μ j hW

/-- **`OpInWg` (field `opIn`) through the per-clock induction.** -/
theorem opInWg_of_perClock {P : DisorderLaw}
    (hs : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QFTyIPC.CollarStripPtDLt Crec P QUConst.qStar QUConst.qStar.par1 γ)
    (h0 : QFTyIOp.Clock0Degg Crec P) (hT : QFTyIPC.TestsOfPremStmt Crec P)
    (hL : QFTyIPC.OpLocUpTo Crec P) (hF : QFTyIPC.OpFormUpTo Crec P) (hPO : QFTyIPC.PassOutStmt Crec P) :
    QRD4S.OpInWg Crec P :=
  QFTyIOp.opInWg_of_ptD (fun γ hγ => QFTyIPC.collarStripPtD_of_lt Crec (hs γ hγ))
    (witTestsg_of_gate fun γ hγ => (t1_of_perClock hT hL hF hPO γ hγ).2) h0

/-- **`OpInFLeaf` (field `opInF`) through the per-clock induction.** -/
theorem opInFLeaf_of_perClock {P : DisorderLaw} (hc : QFTyIPC.CollarOpInFLt Crec P)
    (h0F : QFTyIOpF.Clock0DegFg Crec P) (hT : QFTyIPC.TestsOfPremStmt Crec P)
    (hL : QFTyIPC.OpLocUpTo Crec P) (hF : QFTyIPC.OpFormUpTo Crec P) (hPO : QFTyIPC.PassOutStmt Crec P) :
    QFTyITop.OpInFLeaf Crec P :=
  QFTyIOpF.opInFLeaf_of_collar
    (QFTyIPC.collarOpInFg_of_lt Crec hc (witTestsg_of_gate fun γ hγ => (t1_of_perClock hT hL hF hPO γ hγ).2))
    h0F

/-- **`TypeISrcg` through the per-clock T1 induction.** Leaves: the per-clock strip `CollarStripPtDLt` and the
per-clock formal collar clause `CollarOpInFLt` (t2s), the degenerate clock-0 clauses `Clock0Degg`, `Clock0DegFg`,
the worker statements `TestsOfPremStmt`, `OpLocUpTo`, `OpFormUpTo`, `PassOutStmt` (round 2), and `RadDLeaf`. -/
theorem typeISrcg_of_perClock {P : DisorderLaw}
    (hs : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QFTyIPC.CollarStripPtDLt Crec P QUConst.qStar QUConst.qStar.par1 γ)
    (hc : QFTyIPC.CollarOpInFLt Crec P) (h0 : QFTyIOp.Clock0Degg Crec P) (h0F : QFTyIOpF.Clock0DegFg Crec P)
    (hT : QFTyIPC.TestsOfPremStmt Crec P) (hL : QFTyIPC.OpLocUpTo Crec P) (hF : QFTyIPC.OpFormUpTo Crec P)
    (hPO : QFTyIPC.PassOutStmt Crec P) (hrad : QFTyITop.RadDLeaf Crec P) : QRSM.TypeISrcg Crec P :=
  QFTyIAudit1Top.typeISrcg_of_three P (opInWg_of_perClock hs h0 hT hL hF hPO)
    (opInFLeaf_of_perClock hc h0F hT hL hF hPO) hrad

/-- `typeISrcg_of_perClock` at the top's constant record. -/
theorem typeISrcg_new_of_perClock (P : DisorderLaw)
    (hs : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QFTyIPC.CollarStripPtDLt QRPC.ConstRec.new P QUConst.qStar QUConst.qStar.par1 γ)
    (hc : QFTyIPC.CollarOpInFLt QRPC.ConstRec.new P) (h0 : QFTyIOp.Clock0Degg QRPC.ConstRec.new P)
    (h0F : QFTyIOpF.Clock0DegFg QRPC.ConstRec.new P) (hT : QFTyIPC.TestsOfPremStmt QRPC.ConstRec.new P)
    (hL : QFTyIPC.OpLocUpTo QRPC.ConstRec.new P) (hF : QFTyIPC.OpFormUpTo QRPC.ConstRec.new P)
    (hPO : QFTyIPC.PassOutStmt QRPC.ConstRec.new P) (hrad : QFTyITop.RadDLeaf QRPC.ConstRec.new P) :
    QRSM.TypeISrcg QRPC.ConstRec.new P :=
  typeISrcg_of_perClock hs hc h0 h0F hT hL hF hPO hrad

/-- **Consumer check**: `typeISrcg_new_of_perClock` fills the field `typeI` of the top's input structure. -/
example (P : DisorderLaw) {ι} (h : QR3P.Gen.TopInputsGP P ι)
    (hs : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QFTyIPC.CollarStripPtDLt QRPC.ConstRec.new P QUConst.qStar QUConst.qStar.par1 γ)
    (hc : QFTyIPC.CollarOpInFLt QRPC.ConstRec.new P) (h0 : QFTyIOp.Clock0Degg QRPC.ConstRec.new P)
    (h0F : QFTyIOpF.Clock0DegFg QRPC.ConstRec.new P) (hT : QFTyIPC.TestsOfPremStmt QRPC.ConstRec.new P)
    (hL : QFTyIPC.OpLocUpTo QRPC.ConstRec.new P) (hF : QFTyIPC.OpFormUpTo QRPC.ConstRec.new P)
    (hPO : QFTyIPC.PassOutStmt QRPC.ConstRec.new P) (hrad : QFTyITop.RadDLeaf QRPC.ConstRec.new P) :
    QR3P.Gen.TopInputsGP P ι :=
  { h with typeI := typeISrcg_new_of_perClock P hs hc h0 h0F hT hL hF hPO hrad }

end QFTyIPCTop
