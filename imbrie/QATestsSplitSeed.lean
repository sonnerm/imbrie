import imbrie.QATestsEnds
import imbrie.QATestsTwin
import imbrie.QATestsJoin

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX PX.PW

variable {L : ℕ}


/-- A booking may be represented by two ordinary witness records
on overlapping subintervals. Each part can be delayed independently
until it is selected. At that clock a one-shell word recombines them. -/
def Pieces (X : Partition L) (Y : State L) (b d : ℕ) (B : Finset (Fin X.n)) : Prop :=
  Lifted X Y d B ∨
    ∃ p q : ℕ, b ≤ p ∧ b ≤ q ∧ p+q ≤ d ∧ ∃ U V : Finset (Fin X.n),
      (U ∩ V).Nonempty ∧ B = U ∪ V ∧ Lifted X Y p U ∧ Lifted X Y q V

theorem pieces_small {X : Partition L} {Y : State L} {b d : ℕ} {B : Finset (Fin X.n)}
    (h : Pieces X Y b d B) (hd : d < 2*b) : Lifted X Y d B := by
  rcases h with h | ⟨p,q,hp,hq,hg,-⟩
  · exact h
  omega

theorem pieces_rebook {X X' : Partition L} {Z : GState L}
    {b d : ℕ} {B : Finset (Fin X.n)} (g : GData Z)
    (h : Pieces X Z.st b d B) (hr : X'.Refines g.part) (hs : Z.st.part.Refines g.part) :
    Pieces X' g.out.st b d (X.rebook X' B) := by
  rcases h with h | ⟨p,q,hp,hq,hg,U,V,ho,rfl,hU,hV⟩
  · exact Or.inl (lifted_rebook g h hr hs)
  exact Or.inr ⟨p,q,hp,hq,hg,_,_,rebook_meet X X' ho,union_rebook X X' U V,
    lifted_rebook g hU hr hs,lifted_rebook g hV hr hs⟩

theorem lift_pair {P : PX.Params} {X : Partition L} {Y : GState L}
    (π : I1WPass.Prim Y.st) (hP : P.Valid)
    (hsel : ∀ i, P.a Y.st.k ≤ (Y.st.ord.entry i).grade →
      (Y.st.ord.entry i).grade < P.b Y.st.k →
      i ∈ FC.short P Y.st π (I1JPass.IsLongF P Y.st))
    (hshort : ∀ i ∈ Weak.sel P Y.st, i ∈ FC.short P Y.st π (I1JPass.IsLongF P Y.st))
    {U V : Finset (Fin X.n)} {p q d : ℕ}
    (hU : Lifted X Y.st p U) (hV : Lifted X Y.st q V)
    (ho : (U ∩ V).Nonempty) (hl : P.a Y.st.k ≤ p) (hh : p < P.b Y.st.k)
    (hg : p + q ≤ d) :
    Lifted X (FC.cpassC P Y π (I1JPass.IsLongF P Y.st)).st d (U ∪ V) := by
  intro g hd
  obtain ⟨i,hi,hb⟩ := hU p le_rfl
  have hs := hsel i (hl.trans_eq hi.symm) (hi.trans_lt hh)
  have hc := acc_base_of_short (Finset.mem_filter.mp hs).2
  have hr : Weak.reset P Y.st i ≤ p :=
    (Weak.reset_le_grade P Y.st hP (hl.trans_eq hi.symm)).trans_eq hi
  obtain ⟨k,hk,hc'⟩ := hV (g - Weak.reset P Y.st i) (by omega)
  have he : Weak.tBook Y.st i .base = X.rebook Y.st.part U := by
    simp [Weak.tBook,ShellIx.conns,hb]
  obtain ⟨w,hg',hb'⟩ := ord_exact_shells Y.st π k (hshort k) (fun _ : Fin 1 => i) (fun _ => hs)
    le_rfl (fun _ => .base) (fun _ => hc) (by
      intro j
      obtain ⟨a,ha⟩ := rebook_meet X Y.st.part ho
      rw [he,hc']
      exact ⟨a,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1,
        Finset.mem_union_left _ (Finset.mem_inter.mp ha).2⟩⟩)
  refine ⟨w,hg'.trans ?_,hb'.trans ?_⟩
  · simp only [Fin.sum_univ_one,Weak.tGrade,ShellIx.conns,List.map_nil,List.sum_nil,add_zero,hk]
    omega
  · change _ = X.rebook Y.st.part (U ∪ V)
    rw [union_rebook,he,hc',Finset.union_comm]
    simp

end QATests
