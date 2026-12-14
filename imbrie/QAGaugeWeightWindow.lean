import imbrie.QAGaugeGateRegion
import imbrie.QAGaugeWindowLayer

/-! # The window containing all source atoms for one residual -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW

namespace QAGauge.Budget
open Triangle

variable {L j n : ℕ} {Y : GState L} {P : Params} {i : Y.st.ord.idx}
  {K V : Finset (Fin L)}

def window (Y : GState L) (i : Y.st.ord.idx) :=
  QULocShell.recClos Y i ∪ (touching Y i).biUnion (I1RLDefs.aSupp Y)

theorem layer_inside (Y : GState L) (i : Y.st.ord.idx) :
    layerSites Y.st i ⊆ QULocShell.recClos Y i := by
  unfold layerSites
  rw [I1RPAcc.phys_layer Y]
  intro x hx
  rcases Finset.mem_union.1 hx with h|h
  · exact QULocShell.book_sub_recClos Y i h
  obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.1 h
  exact QULocShell.allClos_recClos Y i j (Finset.mem_filter.1 hj).2.2 (Finset.mem_union_left _ hx)

theorem window_touch (Y : GState L) (i : Y.st.ord.idx) (a : Y.st.aIdx) (ha : a ∈ touching Y i) :
    (I1RLDefs.aSupp Y a).Nonempty ∧ I1RLDefs.aSupp Y a ⊆ window Y i := by
  obtain ⟨z,_,hz⟩ := Finset.not_disjoint_iff.1 (Finset.mem_filter.1 ha).2
  exact ⟨⟨z,Finset.mem_union_left _ hz⟩,(Finset.subset_biUnion_of_mem (I1RLDefs.aSupp Y) ha).trans
    Finset.subset_union_right⟩

theorem window_conn (hb : I1RPShell.Book Y) (a : Y.st.aIdx) (ha : a ∈ Weak.conn Y.st i) :
    (Y.st.atom a).IsPos ∧ I1RLDefs.aSupp Y a ⊆ window Y i := by
  obtain ⟨hp,hh⟩ := I1RPShell.conn_meets (hb.ord i) ha
  exact ⟨hp,(QULocShell.allClos_recClos Y i a hh).trans Finset.subset_union_left⟩

theorem window_ne (Y : GState L) (i : Y.st.ord.idx) : (window Y i).Nonempty :=
  ⟨_,Finset.mem_union_left _ (QULocShell.oSupp_sub_recClos Y i (Finset.mem_insert_self ..))⟩

structure Local (Y : GState L) (i : Y.st.ord.idx) (K : Finset (Fin L)) (n : ℕ) : Prop where
  sub : window Y i ⊆ K
  close : ∀ z ∈ window Y i, within (Y.st.ord.entry i).anchor z (1417*n)
  card : (window Y i).card ≤ 3025*n

theorem local_on_layer (hd : QLPass.AllDiam (617 * QPConstEx.aT (j+1)) Y)
    (hb : I1RPShell.Book Y) (hv : layerSites Y.st i ⊆ V)
    (hn : QPConstEx.aT (j+1) ≤ n) (hc : (Y.st.part.phys (Y.st.ord.entry i).book).card ≤ 183*n)
    (hr : ∀ u ∈ V, ∀ z : Fin L, within u z (833 * QPConstEx.aT (j+1)) → z ∈ K) :
    Local Y i K n := by
  have hh : Y.st.part.phys (Y.st.ord.entry i).book ⊆ V :=
    (Y.st.part.phys_mono (show (Y.st.ord.entry i).book ⊆ Weak.layer Y.st (Y.st.ord.entry i).book from
      Finset.subset_union_left)).trans hv
  have reg := region hd hb hh hn hc hr
  have ht : ∀ x ∈ window Y i, x ∈ K ∧ within (Y.st.ord.entry i).anchor x (1417*n) := by
    intro x hx
    rcases Finset.mem_union.1 hx with h|h
    · obtain ⟨h₁,h₂⟩ := reg.close x h
      exact ⟨reg.inside h,by unfold within; omega⟩
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.1 h
    obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.1 (Finset.mem_filter.1 ha).2
    have hz₀ : z ∈ I1RLDefs.aSupp Y a := Finset.mem_union_left _ hz'
    obtain ⟨h₁,h₂⟩ := reg.close z (layer_inside Y i hz)
    have h₃ := hd a x hx z hz₀
    have h₄ := hd a z hz₀ x hx
    exact ⟨hr z (hv hz) x (by unfold within; omega),by unfold within; omega⟩
  refine ⟨fun x hx => (ht x hx).1,fun x hx => (ht x hx).2,?_⟩
  refine (guard_card (n := 14*n) ?_).trans ?_
  · intro x hx y hy
    obtain ⟨_,h1⟩ := (ht x hx).2
    obtain ⟨h2,_⟩ := (ht y hy).2
    omega
  have h0 := (QPConstEx.aT_pos _).trans_le hn
  omega

theorem local_of_short {s : QULocNF.SelN P Y.st} (hph : P.Cph = 183)
    (hd : QLPass.AllDiam (617 * QPConstEx.aT (j+1)) Y) (hb : I1RPShell.Book Y)
    (hsh : ¬ QUNv.lF P Y s.1) (hs : residSet P Y s ⊆ V)
    (hn : QPConstEx.aT (j+1) ≤ (Y.st.ord.entry s.1).grade)
    (hr : ∀ u ∈ V, ∀ z : Fin L, within u z (833 * QPConstEx.aT (j+1)) → z ∈ K) :
    Local Y s.1 K (Y.st.ord.entry s.1).grade := by
  refine local_on_layer hd hb ((layer_sub _ _).trans ((resid_base_sub P Y s).trans hs)) hn ?_ hr
  have ha : ¬ Weak.IsLongPhys P Y.st s.1 := fun hl => hsh (Or.inl hl)
  have hle : ((Y.st.part.phys (Y.st.ord.entry s.1).book).card : ℝ) ≤
      P.Cph * (Y.st.ord.entry s.1).grade := le_of_not_gt ha
  rw [hph] at hle
  exact_mod_cast hle

end QAGauge.Budget
