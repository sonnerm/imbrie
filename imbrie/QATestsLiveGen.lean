import imbrie.QATestsLiveCarry
import imbrie.QATestsCheap
import imbrie.QATestsStartShell
import imbrie.QATestsShell

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX PX.PW

variable {L s : ℕ}

variable {P : PX.Params} {X : State L} {i : X.ord.idx} {b : ShellIx X.aIdx}
    {Y : GState L} {Q : PX.Params} {π : I1WPass.Prim Y.st}
theorem live_connector {k : Y.st.ord.idx} {S : Finset (Fin L)}
    (hX : GF.RosterSt P X) (hc : LiveCopies X Y.st S)
    (hn : LiveShell (X := X) i b) (hb : b ∈ Weak.acc P X i)
    (ht : X.part.phys (Weak.tBook X i b) ⊆ S)
    (he : (Y.st.ord.entry k).book = X.part.rebook Y.st.part (X.ord.entry i).book)
    {z : X.aIdx} (hz : z ∈ b.conns) :
    ConnectorCover Y.st k (X.part.rebook Y.st.part (X.atom z).book) (X.atom z).grade := by
  have hz' := PX.conns_mem (Finset.mem_filter.mp hb).1 hz
  obtain ⟨hp,hm⟩ := I1MSupp.conn_meets (hX.ordBk i) hz'
  have hsub : (X.atom z).book ⊆ Weak.tBook X i b := by
    intro e he'
    exact Finset.mem_union_right _ ((I1MSupp.mem_foldr_union _ e _).mpr ⟨z,hz,he'⟩)
  have hm := rebook_meet X.part Y.st.part hm
  rcases hc z hp (hn.2 _ hz) ((X.part.phys_mono hsub).trans ht) with h | ⟨d,hp,hbook,hg⟩
  · left
    obtain ⟨c,hc⟩ := hm
    obtain ⟨hc,hc'⟩ := Finset.mem_inter.mp hc
    intro w hw
    exact he.symm.subset ((Finset.card_le_one.mp h w hw c hc).symm ▸ hc')
  rw [← he, ← hbook] at hm
  obtain ⟨c,hc⟩ := hm
  obtain ⟨hc,hc'⟩ := Finset.mem_inter.mp hc
  obtain ⟨x,hx⟩ := Y.st.part.cell_nonempty c
  exact Or.inr ⟨d,conn_of_meet (Y.st.part.cell_subset_phys hc' hx) hp
    (Y.st.part.cell_subset_phys hc hx),hbook,hg⟩

theorem live_gen (hP : P.Valid) (hp : Schedule P) (hq : Schedule Q) (hQ : Q.Valid)
    (hk : X.k = s+1) (hclock : Y.st.k = X.k) (hr : X.part.Refines Y.st.part)
    (hG : Y.st.GradedFinite)
    (hshort : ∀ {i}, i ∈ Weak.sel Q Y.st → i ∈ FC.short Q Y.st π (I1JPass.IsLongF Q Y.st))
    (hacc : ∀ {i}, i ∈ Weak.sel Q Y.st → ∀ {a}, a ∈ Weak.shells Y.st i → a ∈ Weak.acc Q Y.st i)
    (hX : GF.RosterSt P X) (hY : GF.RosterSt Q Y.st)
    {S : Finset (Fin L)} (ho : LiveWindow P X Y.st S) (hc : LiveCopies X Y.st S)
    (hpad : LivePads X Y.st (P.a X.k) S) (hi : i ∈ Weak.sel P X) (hb : b ∈ Weak.acc P X i)
    (hn : LiveShell (X := X) i b) (ht : X.part.phys (Weak.tBook X i b) ⊆ S) :
    Gen Q X.part Y π (Weak.tBook X i b) (Weak.tGrade P X i b) ∧
    Start Q X.part Y π (Weak.tBook X i b) (Weak.tGrade P X i b + (P.a X.k - 1)) := by
  have hprincipal : X.part.phys (X.ord.entry i).book ⊆ S :=
    Finset.Subset.trans (X.part.phys_mono Finset.subset_union_left) ht
  have hband := WeakA.mem_selSet_of_mem_sel P hi
  have hl := ho i hi hn.1 hprincipal
  obtain ⟨k,hg,he⟩ := hl _ le_rfl
  have hsel : k ∈ Weak.sel Q Y.st := by
    rw [WeakA.mem_sel_iff Q hG,Weak.selSet,Set.mem_ofPred_eq,PX.Params.b,hclock,hg,hq.2.2.1,← hp.2.2.1]
    exact hband
  have hreset := reset_of_rebook hp hq hQ hclock hr hg he hband.1
  have hs := hshort hsel
  have hsh := (Finset.mem_filter.mp hb).1
  have hver := fun (z : X.aIdx) (hz : z ∈ b.conns) => live_connector hX hc hn hb ht he hz
  constructor
  · obtain ⟨t,hacc',hbook,hcost⟩ := transferred_shell (hY.ordBk k) (GF.PassAux.posIval Q hY) he b
      hver
    exact ⟨k,hs,t,hacc hsel hacc',hbook,Nat.add_le_add hreset hcost⟩
  refine seed_shell (P := P) (i := i) (b := b) (r := Weak.reset P X i) (a := P.a X.k)
    hsh hX ?_ (fun j hj => hl j ((principal_premium hP hp hk hi).trans hj)) ?_ ?_
  · intro z hz
    refine hpad z (I1MSupp.conn_meets (hX.ordBk i) (PX.conns_mem hsh hz)).1 (hn.2 z hz)
      (Finset.Subset.trans (X.part.phys_mono ?_) ht)
    intro x hx
    exact Finset.mem_union_right _ ((I1MSupp.mem_foldr_union _ x b.conns).mpr ⟨z,hz,hx⟩)
  · refine ⟨k,hs,.base,acc_base_of_short (Finset.mem_filter.mp hs).2,?_,?_⟩
    · simp only [Weak.tBook, he, ShellIx.conns, List.map_nil, List.foldr_nil, Finset.union_empty]
    simpa only [Weak.tGrade,ShellIx.conns,List.map_nil,List.sum_nil,add_zero] using hreset
  intro z hz
  obtain ⟨a,ha,hb',hcost⟩ := cover_single_match (hY.ordBk k) (hver z hz)
  refine ⟨k,hs,a,hacc hsel ha,?_,Nat.add_le_add hreset hcost⟩
  rw [hb',he,union_rebook]

end QATests
