import imbrie.QATestsGenerated

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace QATests

open PX PX.PW

variable {L : ℕ}
variable {m n : ℕ} {A : Fin m → Finset (Fin n)} {U V : Finset (Fin n)}

theorem prepend_retain (ho : (U ∩ V).Nonempty)
    (hr : ∀ i, (A i ∩ (U ∪ V ∪ shellEarlier A i)).Nonempty) :
    let B : Fin (m+1) → Finset (Fin n) := Fin.cons (α := fun _ => Finset (Fin n)) U A
    ∀ i, (B i ∩ (V ∪ shellEarlier B i)).Nonempty := by
  intro B i
  refine Fin.cases ?_ (fun i => ?_) i
  · obtain ⟨x,hx⟩ := ho
    obtain ⟨hx1,hx2⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨hx1,Finset.mem_union_left _ hx2⟩⟩
  obtain ⟨x,hx⟩ := hr i
  obtain ⟨hx1,hx2⟩ := Finset.mem_inter.mp hx
  have he (j : Fin m) : B j.succ = A j := Fin.cons_succ _ _ _
  refine ⟨x,Finset.mem_inter.mpr ⟨by rw [he]; exact hx1,?_⟩⟩
  rcases Finset.mem_union.mp hx2 with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.succ_pos⟩,h⟩)
    exact Finset.mem_union_left _ h
  obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp h
  have hlt : j < i := (Finset.mem_filter.mp hj).2
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j.succ,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Fin.succ_lt_succ_iff.mpr hlt⟩,by rw [he]; exact hxj⟩)

theorem prepend_union (A : Fin m → Finset (Fin n)) (U : Finset (Fin n)) :
    Finset.univ.biUnion (Fin.cons (α := fun _ => Finset (Fin n)) U A) =
      U ∪ Finset.univ.biUnion A := by
  ext x
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_union]
  constructor
  · rintro ⟨i,hi⟩
    revert hi
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Or.inl
    intro h
    rw [Fin.cons_succ] at h
    exact Or.inr ⟨i,h⟩
  rintro (h | ⟨i,hi⟩)
  · exact ⟨0,h⟩
  exact ⟨i.succ,by rw [Fin.cons_succ]; exact hi⟩

theorem gen_prepend {X : Partition L} {Y : GState L} {Q : PX.Params}
    {π : I1WPass.Prim Y.st} {A : Fin m → Finset (Fin X.n)} {c : Fin m → ℕ}
    {U V : Finset (Fin X.n)} {p q d : ℕ}
    (hshort : ∀ i ∈ Weak.sel Q Y.st, i ∈ FC.short Q Y.st π (I1JPass.IsLongF Q Y.st))
    (hU : Gen Q X Y π U p) (hV : Lifted X Y.st q V) (ho : (U ∩ V).Nonempty)
    (hr : ∀ j, (A j ∩ (U ∪ V ∪ shellEarlier A j)).Nonempty)
    (hgen : ∀ j, Gen Q X Y π (A j) (c j)) (hd : p+q + ∑ j, c j ≤ d) :
    Lifted X (FC.cpassC Q Y π (I1JPass.IsLongF Q Y.st)).st d (U ∪ V ∪ Finset.univ.biUnion A) := by
  rw [Finset.union_comm U V,Finset.union_assoc,←prepend_union]
  refine generated (c := Fin.cons (α := fun _ => ℕ) p c) hshort hV (by omega)
    (prepend_retain ho hr) ?_ ?_
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hU
    simp only [Fin.cons_succ]
    exact hgen i
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  omega

end QATests
