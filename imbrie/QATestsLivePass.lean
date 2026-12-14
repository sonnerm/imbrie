import imbrie.QATestsLiveGuard
import imbrie.QATestsArmPass

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX PX.PW

variable {L s : ℕ}

variable {X Y : GState L} {Z : Partition L} {P Q : PX.Params} {I S : Finset (Fin L)}
    {T G : Finset (Fin Z.n)} {a b : ℕ}
    {π : I1WPass.Prim X.st} {π' : I1WPass.Prim Y.st} {lng : X.st.ord.idx → Prop}

theorem ready_pass (h : LiveGuard P Q X Y Z π π' I S T G a b s)
    (hp : ReadyAt X Y Z I S T G b) :
    ReadyAt (FC.cpassC P X π lng) (FC.cpassC Q Y π' (I1JPass.IsLongF Q Y.st))
      Z I S T G b := by
  let V := FC.cpassC P X π lng
  have hf (q : V.st.pend.idx)
      (hq : (∃ w, q = Sum.inl (Sum.inr (Sum.inr w))) ∨ ∃ w, q = Sum.inr w)
      (hn : (V.st.pend.entry q).op ≠ 0) (hi : (V.ori q).I = I) (hs : V.st.part.phys (V.st.pend.entry q).base ⊆ S) :
      Ready V.st.part (FC.cpassC Q Y π' (I1JPass.IsLongF Q Y.st)) Z I T G b
        (V.st.pend.entry q).grade (V.st.pend.entry q).base := by
    have hd : ValidDecomp P X π lng (V.st.pend.entry q).grade (V.ori q).I
        (V.st.part.phys (V.st.pend.entry q).base) :=
      valid_decomp (P := P) (Y := X) (π := π) (lng := lng) h.gate.prim q hq hn
    rw [hi] at hd
    exact live_word h hp hd hs
  rintro ((q | (i | z)) | z) hn hi hs
  · obtain ⟨hp,hr⟩ := hp q hn hi hs
    refine ⟨prepare_passive (X := X) hp h.upper π',?_⟩
    intro hd
    obtain ⟨K,hk,hne,ha⟩ := hr hd
    exact ⟨K,hk,hne,fun k h₁ => available_pass Q Y π' (I1JPass.IsLongF Q Y.st)
      (h.upper.trans (hd.trans h₁)) (ha k h₁)⟩
  · refine ⟨prepared_origin h.refines h.valid hi,?_⟩
    intro hd
    exact False.elim (not_lt_of_ge (h.bound.trans hd) (WeakA.mem_selSet_of_mem_sel P i.2).2)
  · exact hf _ (Or.inl ⟨z,rfl⟩) hn hi hs
  exact hf _ (Or.inr ⟨z,rfl⟩) hn hi hs

end QATests
