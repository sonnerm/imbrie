import imbrie.QAGaugeBuffer
import imbrie.QAGaugeZoneTab
import imbrie.QAGaugeOrigin
import imbrie.QAGaugeFrameND

/-! # The completed pass for frozen frames on a shrinking zone

A margin of one cell and one atom suffices. No selected-record
diameter is needed since the bare buffer holds globally.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS
namespace QAGauge
variable {L : ℕ} {Z : GState L} {X : State L} {F : PP.Reg} {U V : Finset (Fin L)}

structure ZoneND (V : Finset (Fin L)) (Z : GState L) (F : PP.Reg) : Prop where
  inv : QUSv.ZInv V Z.st
  tabs : TabZone V Z.st F
  frame : BFrame Z F

theorem ZoneND.anti (h : ZoneND U Z F) (hv : V ⊆ U) : ZoneND V Z F :=
  ⟨h.inv.anti hv,h.tabs.anti hv,h.frame⟩

theorem ZoneND.start (P : Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder)
    (o : ℤ) (plus : Config L) : ZoneND V (FC.fstartY P n μ ω o L plus) I1Geom.reg0 := by
  have h := QUSup.startS_fstartY_any P n μ ω o L plus
  have hb := FrameND.start P n μ ω o plus
  exact ⟨QUSv.ZInv.of_exact h.s (fun j ht => absurd ht (h.notab j)) V,
    ⟨fun j ht => absurd ht (h.notab j),hb.ne,fun j K r hk => absurd ⟨K,r,hk⟩ (h.notab j)⟩,
    ⟨hb.supp.buffer,hb.frame,hb.off⟩⟩

structure PassMargin (U V : Finset (Fin L)) (X : State L) : Prop where
  sub : V ⊆ U
  cell : ∀ c, ¬ Disjoint (X.part.cell c) V → X.part.cell c ⊆ U
  atom : ∀ j, ¬ Disjoint (X.part.phys (X.atom j).book) V → X.part.phys (X.atom j).book ⊆ U

def outerCells (V : Finset (Fin L)) (X : State L) : Finset (Fin X.part.n) :=
  Finset.univ.filter fun c => Disjoint (X.part.cell c) V

theorem PassMargin.outer (h : PassMargin U V X) : QUZp.outCells U X ⊆ outerCells V X := by
  intro c hc
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _,Classical.byContradiction fun hn =>
    (Finset.mem_filter.1 hc).2 (h.cell c hn)⟩

theorem PassMargin.leave (h : PassMargin U V X) (j : X.aIdx)
    (hj : ¬ X.part.phys (X.atom j).book ⊆ U) : (X.atom j).book ⊆ outerCells V X := by
  intro c hc
  have hd : Disjoint (X.part.phys (X.atom j).book) V := Classical.byContradiction fun hn => hj (h.atom j hn)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _,hd.mono_left (X.part.cell_subset_phys hc)⟩

theorem outer_disjoint (V : Finset (Fin L)) (X : State L) :
    Disjoint V (X.part.phys (outerCells V X)) := by
  refine Finset.disjoint_left.2 fun i hi hc => ?_
  have hd := (Finset.mem_filter.1 (X.part.mem_phys.1 hc)).2
  exact Finset.disjoint_left.1 hd (X.part.mem_cellOf i) hi

theorem ZoneND.pass {w : I1WRun.WSt L} (par : I1FRun.Params) (u : I1WRun.WPar)
    (h : ZoneND U w.Y w.F) (hm : PassMargin U V w.Y.st)
    (hr : GF.RosterSt u.P w.Y.st) (hf : I1VFrame.FA w.Y.st) (hh : I1WHerm.HermSt w.Y.st)
    (hg : ∀ Pc ∈ w.F.cores, (clip L Pc.iv).Nonempty → ∃ c, clip L Pc.guard ⊆ w.Y.st.part.cell c)
    (hk : ∀ Pc ∈ w.F.cores, Pc.iv.Sub Pc.guard) :
    ZoneND V (FC.wPassC par u w) w.F := by
  have hπ := h.frame.prim par u.P w.gt
  have hp : QUZp.PassZ par u.P w.Y.st w.F w.gt U V (outerCells V w.Y.st) := by
    refine ⟨h.tabs.frs hf hh hg hk,h.inv,hr.ordBk,?_,fun j src hj => (h.frame.buf.bare j src hj).1,
      h.tabs.one,hm.sub,hm.outer,hm.leave,outer_disjoint _ _,?_⟩
    · rintro j ⟨p,s,α,I,hj⟩
      exact (hr.posBk j p s α I hj).2
    · intro j src hj i t _
      by_cases ho : bareSites src ⊆ w.Y.st.part.phys (w.Y.st.ord.entry i).book
      · exact Or.inr (ho.trans (w.Y.st.part.phys_mono ((I1MSupp.book_sub_base' w.Y.st i).trans QUZp.self_sub_hatC)))
      · have hd := h.frame.buf.diag j src hj
        exact Or.inl (hπ.A_comm _ _ _ hd (I1MSupp.EC_of_comm hd (h.frame.buf.j5o j src i hj ho)))
  exact ⟨QUZp.zinv_wPassC par u hp,(h.tabs.anti hm.sub).pass u.P _ _,h.frame.pass u.P _ _ hπ⟩

theorem splitNear_of_zone {w : I1WRun.WSt L} {par : I1FRun.Params} {u : I1WRun.WPar}
    (h : ZoneND U (FC.wPassC par u w) w.F) (hv : V ⊆ U) : SplitNear V par u w := by
  intro i hi
  exact (h.inv.atom (.inr ⟨i,hi⟩)).mono
    (Finset.union_subset_union (Finset.Subset.refl _) (Finset.compl_subset_compl.2 hv))

end QAGauge
