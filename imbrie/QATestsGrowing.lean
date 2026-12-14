import imbrie.QATestsStart

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace QATests

open PX PX.PW

variable {L : ℕ}

variable {X : Partition L} {Y : GState L} {Q : PX.Params} {π : I1WPass.Prim Y.st}
    {U V : Finset (Fin X.n)} {p q : ℕ}

/-- A branch can be extended by any further retained generators at their
given prices before charging it as a single ordinary record. -/
def Growing (Q : PX.Params) (X : Partition L) (Y : GState L) (π : I1WPass.Prim Y.st)
    (U : Finset (Fin X.n)) (p : ℕ) : Prop :=
  ∀ {m : ℕ} (A : Fin m → Finset (Fin X.n)) (c : Fin m → ℕ) (d : ℕ), Q.b Y.st.k ≤ d →
    (∀ i, (A i ∩ (U ∪ shellEarlier A i)).Nonempty) →
    (∀ i, Gen Q X Y π (A i) (c i)) → p + ∑ i, c i ≤ d →
    Lifted X (FC.cpassC Q Y π (I1JPass.IsLongF Q Y.st)).st d (U ∪ Finset.univ.biUnion A)

theorem growing_start
    (hshort : ∀ i ∈ Weak.sel Q Y.st, i ∈ FC.short Q Y.st π (I1JPass.IsLongF Q Y.st))
    (h : Start Q X Y π U p) : Growing Q X Y π U p := by
  intro m A c d hd hr hg hc
  exact use_start hshort h hd hr hg hc

theorem growing_mono (h : Growing Q X Y π U p) (hp : p ≤ q) :
    Growing Q X Y π U q := by
  intro m A c d hd hr hg hc
  exact h A c d hd hr hg ((Nat.add_le_add_right hp _).trans hc)

theorem growing_extend (h : Growing Q X Y π U p)
    (hg : Gen Q X Y π V q) (hv : (V ∩ U).Nonempty) :
    Growing Q X Y π (V ∪ U) (q+p) := by
  intro m A c d hd hr hgen hc
  let T : Fin (m+1) → Finset (Fin X.n) := Fin.cons (α := fun _ => Finset (Fin X.n)) V A
  let w : Fin (m+1) → ℕ := Fin.cons (α := fun _ => ℕ) q c
  have ht : ∀ i, Gen Q X Y π (T i) (w i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hg
    simpa only [T,w,Fin.cons_succ] using hgen j
  have hw : p + ∑ i, w i ≤ d := by
    rw [Fin.sum_univ_succ]
    simp only [w,Fin.cons_succ,Fin.cons_zero]
    omega
  have hh := h T w d hd (prepend_retain hv hr) ht hw
  rw [show Finset.univ.biUnion T = V ∪ Finset.univ.biUnion A from prepend_union A V,
    Finset.union_left_comm,← Finset.union_assoc] at hh
  exact hh

theorem growing_close (h : Growing Q X Y π U p) (hb : Q.b Y.st.k ≤ p) :
    Lifted X (FC.cpassC Q Y π (I1JPass.IsLongF Q Y.st)).st p U := by
  let A := fun _ : Fin 0 => (∅ : Finset (Fin X.n))
  have hh := h A (fun _ => 0) p hb (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (by simp)
  have he : Finset.univ.biUnion A = ∅ := by simp
  rw [he,Finset.union_empty] at hh
  exact hh

end QATests
