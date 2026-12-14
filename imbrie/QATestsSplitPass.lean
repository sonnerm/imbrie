import imbrie.QATestsPrepend
import imbrie.QATestsSplitSeed

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace QATests

open PX PX.PW

variable {L : ℕ}


variable {X : Partition L} {Y : GState L} {Q : PX.Params}
    {π : I1WPass.Prim Y.st} {m : ℕ}
    {A : Fin m → Finset (Fin X.n)} {c : Fin m → ℕ}
    {B U V : Finset (Fin X.n)} {p q d : ℕ}

theorem pieces_unselected (hP : Q.Valid)
    (hsel : ∀ i, Q.a Y.st.k ≤ (Y.st.ord.entry i).grade →
      (Y.st.ord.entry i).grade < Q.b Y.st.k →
      i ∈ FC.short Q Y.st π (I1JPass.IsLongF Q Y.st))
    (hshort : ∀ i ∈ Weak.sel Q Y.st, i ∈ FC.short Q Y.st π (I1JPass.IsLongF Q Y.st))
    (h : Pieces X Y.st (Q.a Y.st.k) p B) (hp : Q.b Y.st.k ≤ p) :
    Pieces X (FC.cpassC Q Y π (I1JPass.IsLongF Q Y.st)).st (Q.b Y.st.k) p B := by
  rcases h with h | ⟨d,q,hd,hq,hc,U,V,ho,rfl,hU,hV⟩
  · exact Or.inl (lifted_unselected (Z := Y) Q π (I1JPass.IsLongF Q Y.st) h hp)
  by_cases h1 : d < Q.b Y.st.k
  · exact Or.inl (lift_pair π hP hsel hshort hU hV ho hd h1 hc)
  by_cases h2 : q < Q.b Y.st.k
  · rw [Finset.union_comm]
    rw [Finset.inter_comm] at ho
    exact Or.inl (lift_pair π hP hsel hshort hV hU ho hq h2 (by omega))
  exact Or.inr ⟨d,q,le_of_not_gt h1,le_of_not_gt h2,hc,U,V,ho,rfl,
    lifted_unselected (Z := Y) Q π (I1JPass.IsLongF Q Y.st) hU (le_of_not_gt h1),
    lifted_unselected (Z := Y) Q π (I1JPass.IsLongF Q Y.st) hV (le_of_not_gt h2)⟩

theorem pieces_extend (hP : Q.Valid)
    (hsel : ∀ i, Q.a Y.st.k ≤ (Y.st.ord.entry i).grade →
      (Y.st.ord.entry i).grade < Q.b Y.st.k →
      i ∈ FC.short Q Y.st π (I1JPass.IsLongF Q Y.st))
    (hshort : ∀ i ∈ Weak.sel Q Y.st, i ∈ FC.short Q Y.st π (I1JPass.IsLongF Q Y.st))
    (h : Pieces X Y.st (Q.a Y.st.k) p B) (hm : 1 ≤ m)
    (hr : ∀ j, (A j ∩ (B ∪ shellEarlier A j)).Nonempty)
    (hgen : ∀ j, Gen Q X Y π (A j) (c j)) (hd : p + ∑ j, c j ≤ d) :
    Pieces X (FC.cpassC Q Y π (I1JPass.IsLongF Q Y.st)).st (Q.b Y.st.k) d
      (B ∪ Finset.univ.biUnion A) := by
  rcases h with h | ⟨a,b,ha,hb,hc,U,V,ho,rfl,hU,hV⟩
  · exact Or.inl (generated hshort h hm hr hgen hd)
  by_cases h1 : a < Q.b Y.st.k
  · exact Or.inl (gen_prepend hshort (gen_lifted hP hsel hU ha h1) hV ho hr hgen (by omega))
  by_cases h2 : b < Q.b Y.st.k
  · rw [Finset.union_comm U V] at hr ⊢
    rw [Finset.inter_comm] at ho
    exact Or.inl (gen_prepend hshort (gen_lifted hP hsel hV hb h2) hU ho hr hgen (by omega))
  obtain ⟨J,hJ,hJ'⟩ := split_feasible hr
  have hleft := gen_branch hshort hU (le_of_not_gt h1) hJ hgen
  have hright := gen_branch hshort hV (le_of_not_gt h2) hJ' hgen
  refine Or.inr ⟨_,_,?_,?_,?_,_,_,?_,?_,hleft,hright⟩
  · exact (le_of_not_gt h1).trans (Nat.le_add_right _ _)
  · exact (le_of_not_gt h2).trans (Nat.le_add_right _ _)
  · have := Finset.sum_add_sum_compl J c
    omega
  · obtain ⟨z,hz⟩ := ho
    obtain ⟨hl,hr⟩ := Finset.mem_inter.mp hz
    exact ⟨z,Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hl,Finset.mem_union_left _ hr⟩⟩
  rw [← Finset.union_compl J,Finset.union_biUnion]
  ac_rfl

end QATests
