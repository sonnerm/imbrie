import imbrie.QAEncoderFlatOff
import imbrie.QAEncoderFlatPrice

/-! Operation and label budgets for the packed code. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QAEncoder.Flat
variable {L : ℕ} {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F" => (QXFinal3.F3g Crec) P QUConst.qStar
local notation "Y" => QPBXTCLink.YRuleF3COg Crec (P := P) (q := QUConst.qStar) γ
variable {ω : Disorder} {j : ℕ}

theorem ops (hγ : (F).InRange γ) {i : (QPT2Cover.St F γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} (hf : QPT2Cover.CapFail F γ L ω j i t) {a : QPBXTC.CLEx L}
    (ha : a ∈ QPBXTC.ltsC (QPBXTC.toLExpC Y) L ω j i t)
    (plusAt : ℕ → Config L) (val : QPT2Cat.KRow → ℝ) (keep : QPBXT.SInfo L → QPT2Cat.KRow → Bool)
    (c : ℤ) (piv : FH.BirthRec → Bool) :
    (QPT2Code.compile (QREBRotC.toTermPC QREBRot.chainP (cells a) plusAt val keep c piv (slim a).toL).flow).length ≤
      20000 * QPT2Cover.grade F γ ω L j i := by
  have hm := masks hγ hf (τ := a) (List.mem_filter.mp ha).1
  have ho : 4 + QPBXFlow.opsB a.toL ≤ 151 * QPT2Cover.grade F γ ω L j i := by
    exact_mod_cast QPBXRun.opsRun_F3O_Kg γ hγ (QPBXTCCresFin.spine_F3g hγ)
      (QPBXTCCresFin.coinc_F3g hγ _) (Ko := 151) le_rfl L ω j i t hf a ha
  have hb := operations a
  have hc := QPCodex.RotationMask.cpF3_le_maskMass (cells a) (QPBXEncF.usubF (slim a).toL) (slim a).toL []
  have hp := QPCodex.CellRule.portF3_le_cpF3 (cells a) (QPBXEncF.usubF (slim a).toL) (slim a).toL []
  have hl := QPCodex.CellRule.opsCF3 (cells a) plusAt val keep c piv (slim a).toL
  refine (QREBRotC.opsQC_le_two (cells a) plusAt val keep c piv (slim a).toL
    (QREBRotCW2.costEq QREBAnc.flLocal QREBAnc.spineReorder)
    (QREBRotCW2.bitsCEq QREBAnc.flLocal QREBAnc.spineReorder)).trans ?_
  omega

theorem labels (hγ : (F).InRange γ) {i : (QPT2Cover.St F γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} (hf : QPT2Cover.CapFail F γ L ω j i t) {a : QPBXTC.CLEx L}
    (ha : a ∈ QPBXTC.ltsC (QPBXTC.toLExpC Y) L ω j i t)
    (val : QPT2Cat.KRow → ℝ) (keep : QPBXT.SInfo L → QPT2Cat.KRow → Bool) (c : ℤ) (piv : FH.BirthRec → Bool) :
    ((QPT2Code.compile (QREBRotC.toTermPC QREBRot.chainP (cells a) (QPBXT.plusRun F γ ω L) val keep c piv
      (slim a).toL).flow).map QPT2Code.wlen).sum ≤ 70000 * QPT2Cover.grade F γ ω L j i := by
  have h : a ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO F γ (2/3) L ω j i t)) (QPBXTC.texShellAtC F γ ω L j i t) :=
    (List.mem_filter.mp ha).1
  have hn : a.lEvalC ≠ 0 := of_decide_eq_true (List.mem_filter.mp ha).2
  obtain ⟨g,hg⟩ := off hγ hf h hn val keep c
  have hr := windows hγ hf h g
  have hl := QPCodex.CellRule.labF3_le_costF3 (cells a) (QPBXT.plusRun F γ ω L) val keep c (slim a).toL g
  rw [QREBRotC.win_toTermQC _ _ _ _ _ _ _ (QREBRotCW2.costEq QREBAnc.flLocal QREBAnc.spineReorder)]
  omega

end QAEncoder.Flat
