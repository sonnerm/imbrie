import imbrie.QRCDTgtCases

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX.RS

variable {L : ℕ} {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {j s : ℕ}
    {e : CD.Key} {r : QPT1Price.RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}

/-- The local partition also collapses the whole recorded guard. -/
theorem collapsed_local (hw : QPRLT1.RowWit F par' γ L e r ω H μ j)
    (D : Diag L) (u : QPT1Price.coords e → ℝ) (hs : s ≤ j)
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1) s)) :
    let X := (QUGCbStmt.runLD F par' γ L e r D u (s+1)).Y.st.part
    let G := clip L (I1VCompose.tS τ)
    ∀ x ∈ G, G ⊆ X.cell (X.cellOf x) := by
  intro X G x hx
  obtain ⟨δ,hδ,hk,he⟩ := I1TAdm.mem_birthsAt.mp (List.get_mem (I1OpRun.birthsAt (QPRLT1.decH r.1) s) τ.1)
  have heq : I1VCompose.tS τ = δ.S := by unfold I1VCompose.tS; rw [he]
  obtain ⟨d,hd,hsub⟩ := QRCSD.Tgt.fReg_cover (QPT1Def.WT F par' γ (QPRLT1.ofBox e u)).par hδ (by omega : δ.k < s+1)
  have hg : G ⊆ clip L d := by unfold G; rw [heq]; exact clip_mono hsub
  have hd' : d ∈ (QUGCbStmt.runLD F par' γ L e r D u (s+1)).F.cells := by
    rw [QUGCdPair.runLD_F]
    exact hd
  exact hg.trans (QUGCdReg2.storedOK_runLD hw D u (s+1) (by omega) d hd' x (hg hx)).symm.subset

end QATests
