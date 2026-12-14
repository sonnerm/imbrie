import imbrie.QATestsSeparate
import imbrie.QATestsGuard
import imbrie.QRCDTgtCases

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX PX.RS

variable {L : ℕ} {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {j s : ℕ}
    {e : CD.Key} {r : QPT1Price.RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}

theorem local_guard_cell (hw : QPRLT1.RowWit F par' γ L e r ω H μ j)
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1) s)) :
    ∃ d ∈ (QPT1Def.runT F par' γ L ω μ H (s+1)).F.cells, (I1VCompose.tS τ).Sub d := by
  rw [(QRCLS.runT_kF hw _).2]
  obtain ⟨δ,hδ,hk,hb⟩ := I1TAdm.mem_birthsAt.mp (QUGCdReg.births_decH hw
    (List.get_mem (I1OpRun.birthsAt (QPRLT1.decH r.1) s) τ.1))
  have he : I1VCompose.tS τ = δ.S := by unfold I1VCompose.tS; rw [hb]
  rw [he]
  exact QRCSD.Tgt.fReg_cover (QPT1Def.WT F par' γ ω).par hδ (by omega)

/-- Keep the clock variable abstract when changing between the
prepass partition and the definitionally equal pass partition. -/
theorem stored_prepass (hw : QPRLT1.RowWit F par' γ L e r ω H μ j) (n : ℕ) :
    I1TAdm.StoredOK (QPT1Def.runT F par' γ L ω μ H n).Y.st (QPT1Def.runT F par' γ L ω μ H n).F :=
  stored_witness hw n

theorem meeting_eq_stored {Y : State L} {R : PP.Reg}
    (hok : I1TAdm.StoredOK Y R) {d : PP.Iv} (hd : d ∈ R.cells)
    {T U : Finset (Fin L)} (ht : T.Nonempty) (htu : T ⊆ U) (hu : U ⊆ clip L d) :
    Y.part.meeting T = Y.part.meeting U := by
  refine meeting_same_cell Y.part ht htu ?_
  intro x hx
  exact hu.trans (hok _ hd x (hu hx)).symm.subset

theorem meeting_eq_guard (hw : QPRLT1.RowWit F par' γ L e r ω H μ j)
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1) s)) {T U : Finset (Fin L)} (ht : T.Nonempty)
    (htu : T ⊆ U) (hu : U ⊆ clip L (I1VCompose.tS τ)) :
    let Y := (QPT1Def.runT F par' γ L ω μ H (s+1)).Y.st.part
    Y.meeting T = Y.meeting U := by
  intro Y
  obtain ⟨d,hd,hsub⟩ := local_guard_cell hw τ
  exact meeting_eq_stored (Y := (QPT1Def.runT F par' γ L ω μ H (s+1)).Y.st)
    (stored_prepass hw (s+1)) hd ht htu (hu.trans (clip_mono hsub))

end QATests
