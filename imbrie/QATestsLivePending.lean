import imbrie.QATestsLiveOrd
import imbrie.QATestsPendingWord

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace QATests

open PX PX.PW

variable {L : ℕ}

def ValidPendingSeed (P : PX.Params) (Y : GState L) (I : Finset (Fin L)) (p : ℕ)
    (B : Finset (Fin Y.st.part.n)) : Prop :=
  (∃ i ∈ Weak.sel P Y.st, (Y.st.ord.entry i).grade = p ∧
      Weak.base Y.st i = B ∧ Y.st.part.phys B = I) ∨
  ∃ q : Y.st.pend.idx, (Y.st.pend.entry q).op ≠ 0 ∧ (Y.st.pend.entry q).grade = p ∧
      (Y.st.pend.entry q).base = B ∧ (Y.ori q).I = I

def ValidDecomp (P : PX.Params) (Y : GState L)
    (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)
    (d : ℕ) (I U : Finset (Fin L)) : Prop :=
  ∃ p B, ValidPendingSeed P Y I p B ∧
    ∃ m, ∃ f : Fin m → FC.AccIx P Y.st π lng, 1 ≤ m ∧
    (∀ i, LiveShell (X := Y.st) (f i).1.1 (f i).1.2) ∧ FC.RetK P Y.st π lng B f ∧
    p + ∑ i, Weak.tGrade P Y.st (f i).1.1 (f i).1.2 = d ∧
    Y.st.part.phys (B ∪ Finset.univ.biUnion fun i => Weak.tBook Y.st (f i).1.1 (f i).1.2) = U

theorem valid_decomp {P : PX.Params} {Y : GState L}
    {π : I1WPass.Prim Y.st} {lng : Y.st.ord.idx → Prop}
    (hπ : LivePrim P Y.st π) (q : (FC.cpassC P Y π lng).st.pend.idx)
    (hq : (∃ w, q = Sum.inl (Sum.inr (Sum.inr w))) ∨ ∃ w, q = Sum.inr w) :
    let Z := FC.cpassC P Y π lng
    (Z.st.pend.entry q).op ≠ 0 → ValidDecomp P Y π lng (Z.st.pend.entry q).grade (Z.ori q).I
      (Z.st.part.phys (Z.st.pend.entry q).base) := by
  intro Z hn
  rcases hq with ⟨w | w,rfl⟩ | ⟨w,rfl⟩
  · have hs := residual_seed_book w
    refine ⟨_,_,Or.inl ⟨_,FC.rword_sel _ _ _ _ w,rfl,hs.symm,?_⟩,_,w.1.2.1.2,w.1.2.2.1,(live_op hπ w.1 hn).2,w.1.2.2.2,rfl,rfl⟩
    exact congrArg Y.st.part.phys hs
  · have hh : FC.qOp P Y.st π lng w ≠ 0 := hn
    unfold FC.qOp at hh
    obtain ⟨hn',hl⟩ := nest_live hπ hh
    exact ⟨_,_,Or.inr ⟨w.2.1.1,hn',rfl,rfl,rfl⟩,_,w.2.1.2,w.2.2.1,hl,w.2.2.2,rfl,rfl⟩
  · have hh : FC.zOp P Y.st π lng w ≠ 0 := hn
    unfold FC.zOp at hh
    exact ⟨_,_,Or.inl ⟨_,w.2.1.1.2.1,rfl,rfl,rfl⟩,_,w.2.1.2,w.2.2.1,
      (nest_live hπ hh).2,w.2.2.2,rfl,rfl⟩

end QATests
