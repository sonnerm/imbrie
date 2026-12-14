import imbrie.QATestsLivePrim
import imbrie.QATestsLiveStart
import imbrie.QATestsSplitPass

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX PX.PW

variable {L : ℕ}


theorem zero_residual {X : State L} {P : PX.Params} {π : I1WPass.Prim X}
    (h : LivePrim P X π) (lng : X.ord.idx → Prop) {i : X.ord.idx}
    (hz : (X.ord.entry i).op = 0) : FC.R P X π lng i = 0 := by
  have hA : I1WPass.Aghat P X π i = 0 := Finset.sum_eq_zero (fun a _ => h.shell i a hz)
  simp only [FC.R, hz, I1WPass.goff, h.gd i hz, sub_self, PX.comm, hA, zero_mul, mul_zero, add_zero, ite_self]

theorem live_op {X : State L} {P : PX.Params} {π : I1WPass.Prim X} {lng : X.ord.idx → Prop}
    (h : LivePrim P X π) (w : FC.Word P X π lng) (hn : FC.wOp P X π lng w ≠ 0) :
    (X.ord.entry w.2.1.1.1.1).op ≠ 0 ∧
    ∀ i, LiveShell (X := X) (w.2.1.2 i).1.1 (w.2.1.2 i).1.2 := by
  obtain ⟨hs,hf⟩ := nest_live (lng := lng) (f := w.2.1.2) (A := FC.sOp P X π lng w.2.1.1)
    (c := (FC.coef P X π lng w.2.1.1 w.1 : ℂ)) h hn
  refine ⟨fun hz => hs ?_,hf⟩
  unfold FC.sOp
  split <;> simp_all only [I1WPass.goff, h.gd _ hz,zero_residual h lng hz, sub_zero]

theorem live_pass_ord {X : GState L} {P Q : PX.Params}
    {π : I1WPass.Prim X.st} {lng : X.st.ord.idx → Prop}
    {Y : GState L} {π' : I1WPass.Prim Y.st} {S : Finset (Fin L)}
    (hπ : LivePrim P X.st π)
    (hQ : Q.Valid)
    (hsel : ∀ i, Q.a Y.st.k ≤ (Y.st.ord.entry i).grade →
      (Y.st.ord.entry i).grade < Q.b Y.st.k →
      i ∈ FC.short Q Y.st π' (I1JPass.IsLongF Q Y.st))
    (hshort : ∀ i ∈ Weak.sel Q Y.st, i ∈ FC.short Q Y.st π' (I1JPass.IsLongF Q Y.st))
    (hpre : LivePieces (Q.a Y.st.k) X.st Y.st S)
    (hband : ∀ i ∉ Weak.sel P X.st, Q.b Y.st.k ≤ (X.st.ord.entry i).grade)
    (hgen : ∀ f : FC.AccIx P X.st π lng, LiveShell (X := X.st) f.1.1 f.1.2 →
      X.st.part.phys (Weak.tBook X.st f.1.1 f.1.2) ⊆ S →
      Gen Q X.st.part Y π' (Weak.tBook X.st f.1.1 f.1.2) (Weak.tGrade P X.st f.1.1 f.1.2)) :
    LivePieces (Q.b Y.st.k) (FC.cpassC P X π lng).st
      (FC.cpassC Q Y π' (I1JPass.IsLongF Q Y.st)).st S := by
  rintro (i | w) hn hb
  · exact pieces_unselected hQ hsel hshort (hpre i.1 hn hb) (hband _ i.2)
  obtain ⟨h1,h2⟩ := live_op hπ w.1 hn
  let A := fun i => Weak.tBook X.st (w.1.2.1.2 i).1.1 (w.1.2.1.2 i).1.2
  let c := fun i => Weak.tGrade P X.st (w.1.2.1.2 i).1.1 (w.1.2.1.2 i).1.2
  have hseed : Pieces X.st.part Y.st (Q.a Y.st.k) (X.st.ord.entry w.1.2.1.1.1.1).grade
      (FC.sBook P X.st π lng w.1.2.1.1) := by
    rw [ordinary_seed_book w]
    refine hpre _ h1 (Finset.Subset.trans (X.st.part.phys_mono ?_) hb)
    rw [← ordinary_seed_book w]
    exact Finset.subset_union_left
  refine pieces_extend (A := A) (c := c) hQ hsel hshort hseed w.1.2.2.1 w.1.2.2.2 ?_ le_rfl
  intro i
  refine hgen (w.1.2.1.2 i) (h2 i) (Finset.Subset.trans (X.st.part.phys_mono ?_) hb)
  exact fun x hx => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)

end QATests
