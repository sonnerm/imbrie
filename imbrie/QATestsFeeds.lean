import imbrie.QATestsBranch

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

variable {m n : ℕ} {U V : Finset (Fin n)} {A : Fin m → Finset (Fin n)}

inductive Feeds (U : Finset (Fin n)) (A : Fin m → Finset (Fin n)) : Fin m → Prop
  | direct {i} : (A i ∩ U).Nonempty → Feeds U A i
  | next {i j} : j < i → (A i ∩ A j).Nonempty → Feeds U A j → Feeds U A i

def Feasible (U : Finset (Fin n)) (A : Fin m → Finset (Fin n)) (J : Finset (Fin m)) : Prop :=
  ∀ i ∈ J, (A i ∩ U).Nonempty ∨ ∃ j ∈ J, j < i ∧ (A i ∩ A j).Nonempty

theorem split_feasible (hr : ∀ i, (A i ∩ (U ∪ V ∪ shellEarlier A i)).Nonempty) :
    ∃ J, Feasible U A J ∧ Feasible V A Jᶜ := by
  let J := Finset.univ.filter (Feeds U A)
  have he : ∀ i, i ∈ J ↔ Feeds U A i := fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  refine ⟨J,?_,?_⟩
  · intro i hi
    cases (he i).mp hi with
    | direct h => exact Or.inl h
    | next hlt ht hf => exact Or.inr ⟨_,(he _).mpr hf,hlt,ht⟩
  intro i hi
  have hh : ¬ Feeds U A i := fun h => Finset.mem_compl.mp hi ((he _).mpr h)
  obtain ⟨x,hx⟩ := hr i
  obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
  rcases Finset.mem_union.mp hx' with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact False.elim (hh (.direct ⟨x,Finset.mem_inter.mpr ⟨hx,h⟩⟩))
    exact Or.inl ⟨x,Finset.mem_inter.mpr ⟨hx,h⟩⟩
  obtain ⟨j,hj,h⟩ := Finset.mem_biUnion.mp h
  have hlt := (Finset.mem_filter.mp hj).2
  have ht : (A i ∩ A j).Nonempty := ⟨x,Finset.mem_inter.mpr ⟨hx,h⟩⟩
  exact Or.inr ⟨j,Finset.mem_compl.mpr fun h => hh (.next hlt ht ((he _).mp h)),hlt,ht⟩

theorem feasible_retained {J : Finset (Fin m)} (h : Feasible U A J) (i : Fin J.card) :
    (A (branchIx J i) ∩ (U ∪ shellEarlier (fun l => A (branchIx J l)) i)).Nonempty := by
  rcases h _ (branch_mem J i) with ⟨x,hx⟩ | ⟨j,hj,hlt,x,hx⟩
  · obtain ⟨hl,hr⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨hl,Finset.mem_union_left _ hr⟩⟩
  obtain ⟨l,hl⟩ := (J.orderIsoOfFin rfl).surjective ⟨j,hj⟩
  have he : branchIx J l = j := congrArg Subtype.val hl
  have hl' : l < i := (J.orderIsoOfFin rfl).lt_iff_lt.mp
    (show branchIx J l < branchIx J i by rw [he]; exact hlt)
  obtain ⟨hx1,hx2⟩ := Finset.mem_inter.mp hx
  refine ⟨x,Finset.mem_inter.mpr ⟨hx1,Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl'⟩,?_⟩)⟩⟩
  simpa only [he] using hx2

theorem branch_union (A : Fin m → Finset (Fin n)) (J : Finset (Fin m)) :
    (Finset.univ.biUnion fun i => A (branchIx J i)) = J.biUnion A := by
  ext x
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨_,branch_mem J i,hi⟩
  intro h
  obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp h
  obtain ⟨l,hl⟩ := (J.orderIsoOfFin rfl).surjective ⟨i,hi⟩
  have he : branchIx J l = i := congrArg Subtype.val hl
  exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,by simpa only [he] using hx⟩

end QATests
