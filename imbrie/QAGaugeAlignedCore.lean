import imbrie.QAAlignedDelta
import imbrie.QAGaugeSee

/-! # Endpoint table reads are unchanged by the alignment phase -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS
namespace QAAligned

def TableRead (ρ : QPFRow.FormalRow) (Y : GState ρ.L) (B : PP.Iv) (lead : ℝ) : Prop :=
  (∃ i r, (Y.st.atom i).kind = .table (clip ρ.L B) r) ∧
  ∀ i r, (Y.st.atom i).kind = .table (clip ρ.L B) r →
    QFGeoExit.rowC ρ (ρ.F.plus ρ.L) (Y.st.atom i).op = lead

variable {ρ : QPFRow.FormalRow} {x y : ρ.κ → ℝ} {B : PP.Iv} {v : ℝ}

theorem TableRead.move {Y Y' : GState ρ.L} {Ψ : QPGauge.Phase (Config ρ.L)}
    (h : TableRead ρ Y B v) (hg : QUP3.PRel Ψ Y Y') : TableRead ρ Y' B v := by
  obtain ⟨gs,U,rfl,_⟩ := hg
  refine ⟨h.1,fun i r hi => ?_⟩
  change QFGeoExit.rowC ρ _ (QPGauge.cj Ψ.U (Y.st.atom i).op) = _
  rw [QFGeoExit.rowC,QPGauge.cj_diag_entry,QPGauge.cj_diag_entry]
  exact h.2 i r hi

theorem tableRead_base (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L)
    (hx : QRD7.LocRunHypG ρ x) (h : QAGauge.CoreRead ρ x x B v) :
    TableRead ρ (QRD7.runAG ρ x ρ.clock).Y B v := by
  have he : QFEgNeed.stFz (QRRA.routeAC ρ) x x = QRD7.runAG ρ x ρ.clock :=
    (QAGauge.base_eq_own hD hx le_rfl).trans (QPFRow.runG_own ρ x _).symm
  rw [← he]
  exact h

theorem core_delta {lead : (ρ.κ → ℝ) → ℝ}
    (hx : TableRead ρ (QRD7.runAG ρ x ρ.clock).Y B (lead x))
    (hy : TableRead ρ (QRD7.runAG ρ y ρ.clock).Y B (lead y))
    (hg : ∃ Ψ, QPD7.GRelF Ψ (QRD7.runAG ρ y ρ.clock) ((pair ρ x y).rB ρ.clock)) :
    CoreDelta ρ x y B lead := by
  obtain ⟨Ψ,hΨ⟩ := hg
  obtain ⟨⟨i,r,hi⟩,ha⟩ := hx
  have hb := (hy.move hΨ.1.1).2
  have hp : (QRD7.runAG ρ x ρ.clock).Y.st.plus = ρ.F.plus ρ.L :=
    QPFRowGen.runG_plus ρ _ _ x ρ.clock
  have ha' := ha i r hi
  rw [← hp] at ha' hb
  exact ⟨i,r,hi,fun E => QFEgLd.sum_dRow_tab (ρ := ρ) (w := QRD7.runAG ρ x ρ.clock)
    (w' := (pair ρ x y).rB ρ.clock) E hi ha' hb⟩

theorem safe_small {F : QPRun.RuleFam} {γ : ℝ} {c : QPT2Cat.T2Class} {h : QPT2Cat.KRow} {b : FH.BirthRec}
    (hs : QPGeoFz.safeK F γ 1024 c h b) : QPGeoFz.safeK F γ 2 c h b := by
  refine ⟨hs.1,?_,fun p hp t ht => ?_⟩
  · linarith [hs.2.1]
  · linarith [hs.2.1,hs.2.2 p hp t ht]

end QAAligned
