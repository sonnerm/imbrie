import imbrie.QRCLEdge
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QRCLRun · run facts `FreeBack`, `CoreFree`, `PassDiag` of `QRCLEdge` (items 9-10 of `QRCL_workorder.md`)

Log: `QR_CL_log.md`, section "Items 9-10". Proved for a generic rule family `F`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRCL

open MBL ImbrieModel PX PX.RS I1OpStep I1OpRun QPRun QPT1Def QPT1Price QPRLT1

section Run
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)

theorem coreFree_proof : CoreFree F par' γ := by
  intro L e r ω H μ j hW D x k hk z hz c hc hzc
  have hP := QUGCdReg2.pcoh_runLD hW D x k (by omega)
  obtain ⟨i, hi, hi2⟩ := hP.free _ hz
  have hzi : z = i := by
    have := (QUGCbStmt.runLD F par' γ L e r D x k).Y.st.part.mem_cellOf z
    rw [hi] at this; simpa using this
  subst hzi
  have hF : (QUGCbStmt.runLD F par' γ L e r D x k).F = I1Geom.fReg F.par (decH r.1) k :=
    QUGCdPair.runLD_F (F := F) (par' := par') (γ := γ) (e := e) (r := r) D x k
  rw [hF, QUGCdReg.fReg_decH hW (by omega)] at hc
  have hwf := QUSw.wfReg_restrict (GF.adm_of_admC hW.2.1).1 (Qiv e) k
  obtain ⟨d, hd, hsub⟩ := hwf.k2.1 c hc
  apply hi2 d
  · rw [hF, QUGCdReg.fReg_decH hW (by omega)]; exact hd
  · exact clip_mono hsub hzc

theorem freeBack_proof : FreeBack F par' γ := by
  intro L e r ω H μ j hW D x k hk z hz
  have hP1 := QUGCdReg2.pcoh_runLD hW D x (k + 1) (by omega)
  have hP0 := QUGCdReg2.pcoh_runLD hW D x k (by omega)
  obtain ⟨i, hi, hi2⟩ := hP1.free _ hz
  have hzi : z = i := by
    have := (QUGCbStmt.runLD F par' γ L e r D x (k + 1)).Y.st.part.mem_cellOf z
    rw [hi] at this; simpa using this
  subst hzi
  have hF1 : (QUGCbStmt.runLD F par' γ L e r D x (k + 1)).F.cells =
      (commitBs (cfg (WT F par' γ (ofBox e x)).par (QUGCbStmt.runLD F par' γ L e r D x k).Y.st.k)
        (QUGCbStmt.runLD F par' γ L e r D x k).F (birthsAt (decH r.1) k)).cells := rfl
  have hC := QUGCdReg.reg_runLD hW D x (t := k) (by omega)
  refine ⟨?_, ?_⟩
  · by_contra hn
    have hn' : (QUGCbStmt.runLD F par' γ L e r D x k).Y.st.isPart
        ((QUGCbStmt.runLD F par' γ L e r D x k).Y.st.part.cellOf z) = true := by
      unfold FreeAt at hn; simpa using hn
    obtain ⟨d, hd, hcell⟩ := hP0.stored _ hn'
    have hzc : z ∈ clip L d := hcell ▸ (QUGCbStmt.runLD F par' γ L e r D x k).Y.st.part.mem_cellOf z
    obtain ⟨d', hd', hsub⟩ := I1TAdm.commitBs_cells_sub _ (birthsAt (decH r.1) k) _ d hd
    exact hi2 d' (by rw [hF1]; exact hd') (clip_mono hsub hzc)
  · intro β hβ
    have hg := I1TAdm.guard_mem_commitBs (cfg (WT F par' γ (ofBox e x)).par
        (QUGCbStmt.runLD F par' γ L e r D x k).Y.st.k) (birthsAt (decH r.1) k)
      (QUGCbStmt.runLD F par' γ L e r D x k).F (I1TAdm.guards_notSub hC) β hβ
    have hBS := hC.BS β hβ
    have hcl : ∀ d ∈ (commitBs (cfg (WT F par' γ (ofBox e x)).par
        (QUGCbStmt.runLD F par' γ L e r D x k).Y.st.k)
        (QUGCbStmt.runLD F par' γ L e r D x k).F (birthsAt (decH r.1) k)).cells, z ∉ clip L d :=
      fun d hd => hi2 d (by rw [hF1]; exact hd)
    exact ⟨fun h => hcl _ hg (clip_mono hBS h), hcl _ hg⟩

end Run
end QRCL
