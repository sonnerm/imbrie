import imbrie.QAExteriorStrong
import imbrie.I1OpStep
import imbrie.QRLEStepAux

/-! # Local strong step with the actual two diagonalizations -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW PX.RS I1OpStep

namespace QAExterior
variable {L : ℕ} {P P' : PX.Params} {Z Z' : GState L} {R : PP.Reg}
  {bs : List QUO2aRun.Trip} {K Kv W : Finset (Fin L)}

theorem StrongSide.rot (a : StrongSide P Z R bs W Kv) (D : RS.Diag L)
    (hBS : ∀ q ∈ bs, q.2.1.Sub q.2.2) :
    QUGCfStep.RotSupp (fun q => sRot P D Z q.1 q.2.1) bs Kv := by
  have hall : ∀ q ∈ bs, (clip L q.2.1).Nonempty →
      MFI.SupportedOn (clip L q.2.2) (sRot P D Z q.1 q.2.1).val := by
    intro q hq hne
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hq
    exact I1VFrame.sRot_supp P D Z (clip_mono (hBS _ hq)) (a.supp ⟨i,hne⟩)
  exact ⟨fun q hq hn => QLPass.supp_mono (hall q hq hn) Finset.subset_union_left,
    fun q hq hn _ => hall q hq hn⟩

theorem strong (D : RS.Diag L) {c : PP.StepCfg} {F : PP.Reg}
    (hPa : P'.a = P.a) (hY : QRLE.LocY Kv Z Z')
    (i1 : I1RLRun.InterOK Z) (i2 : I1RLRun.InterOK Z')
    (ha0 : ∀ q ∈ bs, q.1.Sub q.2.1 ∧ q.2.1.Sub q.2.2)
    (hW : QPRLV2.BoxOK bs K W Kv)
    (hsep : ∀ τ τ' : TIx L bs, τ ≠ τ' →
      Disjoint (clip L (I1VCompose.tS τ)) (clip L (I1VCompose.tS τ')))
    (a : StrongSide P Z (cc (commitBs c F bs)) bs W Kv)
    (a' : StrongSide P' Z' (cc (commitBs c F bs)) bs W Kv) :
    QRLE.LocY K (QUO2aRun.opStepT P c Z F bs (fun i => sRot P D Z (bs.get i).1 (bs.get i).2.1) (fun _ => false)).1
      (QUO2aRun.opStepT P' c Z' F bs (fun i => sRot P' D Z' (bs.get i).1 (bs.get i).2.1) (fun _ => false)).1 := by
  have hK := hW.kw.trans hW.wv
  have heq : ∀ q ∈ bs, (clip L q.2.1).Nonempty → I1RLStepAux.NearK W q →
      sRot P D Z q.1 q.2.1 = sRot P' D Z' q.1 q.2.1 := by
    intro q hm hn hw
    obtain ⟨el,hv⟩ := hY.1
    have he := QPGLoc.birthOp_eq (P := P) (P' := P') el hv (QPGLoc.b_eq_of hPa el.k_eq)
      (a.read q hm hn hw) (a'.read q hm hn hw)
    unfold sRot
    rw [he]
  have hloc := strong_values D (fun _ => false) hK hPa hY.1 i1 i2 ha0 hW hsep a a'
    (a.rot D (fun q hq => (ha0 q hq).2)) (a'.rot D (fun q hq => (ha0 q hq).2)) heq
  constructor
  · exact QPLR.locEq_trans (QPLR.locEq_stripW _ _)
      (QPLR.locEq_trans hloc (QPLR.locEq_stripW _ _).symm)
  · refine QRLE.cellGt_opStepT hK hY ?_
    intro τ hτ
    obtain ⟨s0,hs0⟩ := τ.2
    have hmem : (clip L (bs.get τ.1).2.1).min' ⟨s0,hs0⟩ ∈
        (sPart L (cc (commitBs c F bs))).cell (sCell (cc (commitBs c F bs)) bs τ) :=
      (sPart L (cc (commitBs c F bs))).mem_cellOf _
    have hB := Finset.min'_mem (clip L (bs.get τ.1).2.1) ⟨s0,hs0⟩
    have hm := List.get_mem bs τ.1
    exact heq _ hm τ.2 ⟨_,Finset.mem_inter.mpr
      ⟨clip_mono (ha0 _ hm).2 hB,hW.kw (hτ hmem)⟩⟩

end QAExterior
