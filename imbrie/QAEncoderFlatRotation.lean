import imbrie.QAEncoderFlatGauge
import imbrie.QAEncoderFlatSpan
import imbrie.QAEncoderFlatZone
import imbrie.QAEncoderFlatCharge

/-! The complete rotation-chain estimate for the packed cell map. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QAEncoder.Flat.Tariff
variable {L : ℕ}
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F" => QXFinal3.F3g Crec P QUConst.qStar

theorem rotation (hγ : (F).InRange γ) {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} (hf : QPT2Cover.CapFail F γ L ω j i t) {a : QPBXTC.CLEx L}
    (ha : a ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO F γ (2/3) L ω j i t))
      (QPBXTC.texShellAtC F γ ω L j i t))
    (g : QPBXEncF.Gd) :
    QREBRot.rotR (fun c A D => QPBXFlowBits.bitsL (QREBRot.chainP c A D)) (QPBXT.plusRun F γ ω L)
      (QPT2RL.actRow F γ L ω) (fun _ _ => true) (QPBXEncF.usubF (slim a).toL)
      (QPCodex.CellRule.restrictGuide (cells a) (QPBXEncF.usubF (slim a).toL) (slim a).toL g)
      (slim a).toL [] (CD.lo (QPT2Cover.key F γ ω L j i)+1) (fun _ => false) ≤
      7376 * QPT2Cover.grade F γ ω L j i := by
  let cut := QPBXTCLink.cutYO F γ (2/3) L ω j i t
  let f : Meter.Frame L := ⟨a,QPCodex.CellRule.physicalClock F γ L ω j i t cut,
    fun _ => false,cut,QPBXEncF.newCells F γ ω L⟩
  let W := QPLiveM.rootS (QPBXTC.texShellAtC F γ ω L j i t)
  have hu : f.U = QPBXT.img W := by
    change QPBXEncF.usubF (slim a).toL = _
    rw [tracked]
    exact QPCodex.tracked_eq_rootWindow (QXFinal.legal_X P.densityBound hγ) hf.1 j i t _ ha
  have hc : ∀ p s, f.clk p = some s → s < j := QPCodex.CellRule.clockAt_lt _ _ _
  have hb : ∀ p (V : Op L) S z z' b, QPBXEncG.atP f.root p = some (.un (.conj V) S z z' b) →
      QPBXEncF.ndS V ⊆ QPBXT.img (((f.clk p).map f.N).getD ∅) := by
    intro p V S z z' b hp
    obtain ⟨s,_,hs,hn⟩ := (position ha hp).born
    change f.clk p = some s at hs
    rw [hs]
    exact hn
  have hh := paid f W j hb hu hc (fun s => Chain.nearby hγ hf.1 s W)
  let c := CD.lo (QPT2Cover.key F γ ω L j i)+1
  have hx := charge hh (QPBXT.plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) g
    (slim a).toL [] c (fun _ => false) (QPBXEncG.atP_nil _)
  have hn : (Meter.heads f (slim a).toL [] c : ℝ) ≤ 2048 * QPT2Cover.grade F γ ω L j i := by
    have he : f.fee (slim a) [] c ≤ 2048 * QPT2Cover.grade F γ ω L j i :=
      Meter.budget hγ hf ha (fun _ => false)
    unfold Meter.Frame.fee at he
    exact_mod_cast (show Meter.heads f (slim a).toL [] c ≤ 2048 * QPT2Cover.grade F γ ω L j i by omega)
  have hb := total hγ hf ha
  have h := hx.trans (mul_le_mul_of_nonneg_left (add_le_add hn hb) (by norm_num : (0:ℝ) ≤ 2))
  rw [← add_mul,← mul_assoc,show (2:ℝ)*(2048+1640) = 7376 by norm_num] at h
  exact_mod_cast h

end QAEncoder.Flat.Tariff
