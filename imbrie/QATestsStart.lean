import imbrie.QATestsPrepend

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace QATests

open PX PX.PW

variable {L : ℕ}
variable {X : Partition L} {Y : GState L} {Q : PX.Params}
    {π : I1WPass.Prim Y.st} {m : ℕ}
    {A : Fin m → Finset (Fin X.n)} {c : Fin m → ℕ}
    {U : Finset (Fin X.n)} {p d : ℕ}

/-- Start a new word with either a retained principal, or one positive
connector as the seed and the rest of the shell as the generator. -/
def Start (Q : PX.Params) (X : Partition L) (Y : GState L) (π : I1WPass.Prim Y.st)
    (U : Finset (Fin X.n)) (p : ℕ) : Prop :=
  Lifted X Y.st p U ∨
    ∃ K T : Finset (Fin X.n), T ∪ K = U ∧ (T ∩ K).Nonempty ∧
      ∃ a b : ℕ, Gen Q X Y π T a ∧ Lifted X Y.st b K ∧ a+b ≤ p

theorem use_start (hshort : ∀ i ∈ Weak.sel Q Y.st, i ∈ FC.short Q Y.st π (I1JPass.IsLongF Q Y.st))
    (h : Start Q X Y π U p) (hb : Q.b Y.st.k ≤ d)
    (hr : ∀ j, (A j ∩ (U ∪ shellEarlier A j)).Nonempty)
    (hgen : ∀ j, Gen Q X Y π (A j) (c j)) (hd : p + ∑ j, c j ≤ d) :
    Lifted X (FC.cpassC Q Y π (I1JPass.IsLongF Q Y.st)).st d (U ∪ Finset.univ.biUnion A) := by
  rcases h with h | ⟨K,T,rfl,ho,a,b,ha,hb',hcost⟩
  · by_cases hm : 1 ≤ m
    · exact generated hshort h hm hr hgen hd
    have hzero : m = 0 := by omega
    subst m
    have he : Finset.univ.biUnion A = ∅ := by simp
    rw [he,Finset.union_empty]
    exact lifted_unselected (Z := Y) Q π (I1JPass.IsLongF Q Y.st)
      (fun g hg => h g (by omega)) hb
  exact gen_prepend hshort ha hb' ho hr hgen (by omega)

end QATests
