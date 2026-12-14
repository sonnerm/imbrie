import imbrie.QAEncoderClean
import imbrie.QAEncoderFlatRun
import imbrie.QAEncoderFlatFixed
import imbrie.QAEncoderFlatInitial
import imbrie.QAEncoderFlatMass
import imbrie.QAEncoderFeeRun

/-! # Off-rotation window bound for the packed encoder

The initial discrepancy is erased by the top shell. Every retained
rotation acts transparently on the tracked slots of its operand.
The only other charges are fixed writes and connector jumps.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX

namespace QAEncoder.Flat

variable {L : ℕ} {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F" => (QXFinal3.F3g Crec) P QUConst.qStar

theorem off {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {a : QPBXTC.CLEx L}
    (hγ : (F).InRange γ) (hf : QPT2Cover.CapFail F γ L ω j i t)
    (ha : a ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO F γ (2/3) L ω j i t))
      (QPBXTC.texShellAtC F γ ω L j i t))
    (hn : a.lEvalC ≠ 0) (val : QPT2Cat.KRow → ℝ) (keep : QPBXT.SInfo L → QPT2Cat.KRow → Bool) (c : ℤ) :
    ∃ g, QPCodex.CellRule.costF3 (cells a) (QPBXT.plusRun F γ ω L) val keep c (slim a).toL g ≤
      QREBGuide.rotWin (cells a) (QPBXEncF.usubF (slim a).toL) g (slim a).toL [] +
        15413 * QPT2Cover.grade F γ ω L j i := by
  obtain ⟨u,v,g,hg⟩ := Thread.witness hn
  obtain ⟨g',_,_,hc,hw⟩ := transfer _ _ _ _ _ _ hg
  refine ⟨g',?_⟩
  have h := QXFinal.legal_X P.densityBound hγ
  have hs := slots (Thread.physical_slots ha)
  have hz := (root h hf.1 ha).clear
  have ht := clear_code (cells a) (fun _ => (F).plus L) (QPBXEncF.usubF (slim a).toL) g' (slim a)
    [] false ∅ u v hs hw hz c ∅ (disjoint_empty_left _)
  let E := Trace.bits (QPBXEncF.usubF (slim a).toL) (u - (F).plus L)
  have he : E ⊆ QPBXT.img (QPLiveM.rootS (QPBXTC.texShellAtC F γ ω L j i t)) := by
    rw [← QPCodex.tracked_eq_rootWindow h hf.1 j i t _ ha,← tracked a]
    exact inter_subset_right
  have hr : QPBXFlow.hullLen E ≤ 549 * QPT2Cover.grade F γ ω L j i := by
    apply (Trace.hull_bound he).trans
    exact_mod_cast QPLiveM.rootWinR_F3_549g hγ L ω j i t hf
  have hi := Trace.Packed.initial ha (cells a) (fun _ => (F).plus L)
    (QPBXEncF.usubF (slim a).toL) g' c E he
  dsimp only at hi
  rw [ht] at hi
  rw [show QPBXT.plusRun F γ ω L = fun _ => (F).plus L from funext (Trace.plus_constant F γ ω L),
    Trace.guide_cost hs hw.program,Trace.fixed_cost,hi]
  have hf' := fixed (cells a) (QPBXEncF.usubF a.toL) g g' a [] (Thread.physical_slots ha) (fun _ => hc)
  have hf₀ := Fees.fixed hγ hf ha (cells a) hg
  have hf₁ := Mass.total_root hγ hf ha
  rw [tracked]
  omega

end QAEncoder.Flat
