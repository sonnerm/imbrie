import imbrie.QATestsFeeds
import imbrie.QATestsTwin
import imbrie.QATestsJoin

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX PX.PW

variable {L : ℕ} {X : Partition L} {Y : GState L} {Q : PX.Params}
    {π : I1WPass.Prim Y.st} {m : ℕ}
    {A : Fin m → Finset (Fin X.n)} {c : Fin m → ℕ}
    {U : Finset (Fin X.n)} {p d : ℕ}

def Gen (Q : PX.Params) (X : Partition L) (Y : GState L) (π : I1WPass.Prim Y.st)
    (U : Finset (Fin X.n)) (p : ℕ) : Prop :=
  ∃ i ∈ FC.short Q Y.st π (I1JPass.IsLongF Q Y.st),
    ∃ b ∈ Weak.acc Q Y.st i, Weak.tBook Y.st i b = X.rebook Y.st.part U ∧
      Weak.tGrade Q Y.st i b ≤ p

theorem gen_lifted (hP : Q.Valid)
    (hsel : ∀ i, Q.a Y.st.k ≤ (Y.st.ord.entry i).grade →
      (Y.st.ord.entry i).grade < Q.b Y.st.k →
      i ∈ FC.short Q Y.st π (I1JPass.IsLongF Q Y.st))
    (hU : Lifted X Y.st p U) (hl : Q.a Y.st.k ≤ p) (hh : p < Q.b Y.st.k) :
    Gen Q X Y π U p := by
  obtain ⟨i,hi,hb⟩ := hU p le_rfl
  have hs := hsel i (hl.trans_eq hi.symm) (hi.trans_lt hh)
  refine ⟨i,hs,.base,acc_base_of_short (Finset.mem_filter.mp hs).2,?_,?_⟩
  · simp [Weak.tBook,ShellIx.conns,hb]
  simpa only [Weak.tGrade, ShellIx.conns,List.map_nil,List.sum_nil,add_zero]
    using (Weak.reset_le_grade Q Y.st hP (hl.trans_eq hi.symm)).trans_eq hi

theorem generated (hshort : ∀ i ∈ Weak.sel Q Y.st, i ∈ FC.short Q Y.st π (I1JPass.IsLongF Q Y.st))
    (h : Lifted X Y.st p U) (hm : 1 ≤ m)
    (hr : ∀ j, (A j ∩ (U ∪ shellEarlier A j)).Nonempty)
    (hgen : ∀ j, Gen Q X Y π (A j) (c j)) (hd : p + ∑ j, c j ≤ d) :
    Lifted X (FC.cpassC Q Y π (I1JPass.IsLongF Q Y.st)).st d (U ∪ Finset.univ.biUnion A) := by
  intro g hg'
  unfold Gen at hgen
  choose i hi b hb he hg using hgen
  let cost := ∑ j, Weak.tGrade Q Y.st (i j) (b j)
  have hcost : cost ≤ ∑ j, c j := Finset.sum_le_sum (fun j _ => hg j)
  obtain ⟨k,hgk,hbk⟩ := h (g-cost) (by omega)
  obtain ⟨w,hw,hb'⟩ := ord_exact_shells Y.st π k (hshort k) i hi hm b hb (by
    intro j
    simp only [he,hbk,← rebook_word]
    exact rebook_meet X Y.st.part (hr j))
  refine ⟨w,hw.trans ?_,hb'.trans ?_⟩
  · rw [hgk]
    exact Nat.sub_add_cancel (by omega)
  change _ = X.rebook Y.st.part (U ∪ Finset.univ.biUnion A)
  rw [rebook_word]
  simp only [he,hbk]

theorem gen_branch (hshort : ∀ i ∈ Weak.sel Q Y.st, i ∈ FC.short Q Y.st π (I1JPass.IsLongF Q Y.st))
    (h : Lifted X Y.st p U) (hp : Q.b Y.st.k ≤ p)
    {J : Finset (Fin m)} (hj : Feasible U A J)
    (hgen : ∀ j, Gen Q X Y π (A j) (c j)) :
    Lifted X (FC.cpassC Q Y π (I1JPass.IsLongF Q Y.st)).st
      (p + ∑ j ∈ J, c j) (U ∪ J.biUnion A) := by
  by_cases hn : 1 ≤ J.card
  · rw [← branch_sum J,← branch_union A J]
    exact generated (A := fun i => A (branchIx J i)) (c := fun i => c (branchIx J i))
      hshort h hn (feasible_retained hj) (fun i => hgen _) le_rfl
  have he : J = ∅ := Finset.card_eq_zero.mp (by omega)
  rw [he, Finset.sum_empty,Finset.biUnion_empty,Finset.union_empty,add_zero]
  exact lifted_unselected (Z := Y) Q π (I1JPass.IsLongF Q Y.st) h hp

end QATests
