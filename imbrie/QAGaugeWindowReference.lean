import imbrie.QAGaugeWindowPrepare

/-! # Local reference of the short residual

Only atoms meeting the first layer of the seed's booking can enter
the residual commutator. Support elsewhere on the chain may leak
outside the current zone. The two samples need no diagonality.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW

namespace QAGauge

variable {L : ℕ} {Y : GState L} {X : State L} {P : Params} {Z : Finset (Fin L)}

def layerSites (X : State L) (i : X.ord.idx) :=
  X.part.phys (Weak.layer X (X.ord.entry i).book)

def refOn (X : State L) (S : Finset (Fin L)) : Op L :=
  ∑ j ∈ Finset.univ.filter (fun j => ¬ Disjoint S (X.part.phys (X.atom j).book)), (X.atom j).op

theorem refOn_eq {S : Finset (Fin L)} {A : Op L} (hz : QUSv.ZInv Z X)
    (hv : S ⊆ Z) (ha : MFI.SupportedOn S A) : PX.comm A X.D = PX.comm A (refOn X S) := by
  unfold State.D refOn
  rw [I1MSupp.comm_sum_right,I1MSupp.comm_sum_right,Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hd : Disjoint S (X.part.phys (X.atom j).book)
  · have ht : Disjoint S (X.part.phys (X.atom j).book ∪ Zᶜ) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      rcases Finset.mem_union.1 hy with hy | hy
      · exact Finset.disjoint_left.1 hd hx hy
      exact (Finset.mem_compl.1 hy) (hv hx)
    rw [ite_eq_right (not_not.mpr hd),PX.comm,(BoundedMBL.commute_supported_disjoint ha (hz.atom j) ht).eq,sub_self]
  · rw [ite_eq_left hd]

theorem agg_layer (P : Params) (par : I1FRun.Params) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ)
    (hb : I1RPShell.Book Y) (i : Y.st.ord.idx)
    (ho : MFI.SupportedOn (Y.st.part.phys (Y.st.ord.entry i).book) (Y.st.ord.entry i).op) :
    MFI.SupportedOn (layerSites Y.st i)
      (I1WPass.Aghat P Y.st (I1WTRun.compPrimT par P F gt Y.st) i) := by
  unfold I1WPass.Aghat
  refine IntervalAverage.SupportedOn.sum' _ fun t ht => ?_
  have ht' : t ∈ Weak.shells Y.st i := (Finset.mem_filter.mp ht).1
  have hc : ∀ j ∈ t.conns, PV.IsIval (Y.st.atom j).book :=
    fun j hj => (hb.pos j (I1MSupp.conn_meets (hb.ord i) (conns_mem ht' hj)).1).2
  have hs := I1MSupp.shellS_supp P (I1WPrim.coreUnits F gt) t (hb.ord i) ho hc
  exact WeakB.supp_smul _ (hs.mono (Y.st.part.phys_mono (I1MSupp.tBook_sub_layer (hb.ord i) ht')))

def correction (P : Params) (U : I1WRun.WSt L) (par : I1FRun.Params) (i : U.Y.st.ord.idx) : Op L :=
  PX.comm (I1WPass.Aghat P U.Y.st (I1WTRun.compPrimT par P U.F U.gt U.Y.st) i)
    (refOn U.Y.st (layerSites U.Y.st i))

theorem short_eq (P : Params) (U : I1WRun.WSt L) (par : I1FRun.Params) (i : U.Y.st.ord.idx)
    (hb : I1RPShell.Book U.Y) (hz : QUSv.ZInv Z U.Y.st)
    (hi : ¬ QUNv.lF P U.Y i) (hv : U.Y.st.part.phys (Weak.base U.Y.st i) ⊆ Z) :
    let π := I1WTRun.compPrimT par P U.F U.gt U.Y.st
    QULocNF.RN P U.Y.st (QUNv.lF P U.Y) π i = ((U.Y.st.ord.entry i).op - π.gd i) + correction P U par i := by
  have ho := hz.ordIn i ((U.Y.st.part.phys_mono (I1MSupp.book_sub_base' U.Y.st i)).trans hv)
  have hs : layerSites U.Y.st i ⊆ Z :=
    (U.Y.st.part.phys_mono (I1MSupp.layer_sub_base U.Y.st i)).trans hv
  intro π
  rw [QULocNF.RN,ite_eq_right hi,refOn_eq hz hs (agg_layer P par U.F U.gt hb i ho)]
  rfl

theorem resid_base_sub (P : Params) (Y : GState L) (i : QULocNF.SelN P Y.st) :
    Y.st.part.phys (Weak.base Y.st i.1) ⊆ residSet P Y i :=
  Finset.subset_union_right.trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))

end QAGauge
