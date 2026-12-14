import imbrie.QATestsLivePrim
import imbrie.QATestsLiveStart

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX PX.PW

variable {L s : ℕ}

/-- Every selected nonzero ordinary entry has an exact copy, because
the upper cutoff is strictly below twice the lower cutoff. -/
def LiveWindow (P : PX.Params) (X Y : State L) (S : Finset (Fin L)) : Prop :=
  ∀ i ∈ Weak.sel P X, (X.ord.entry i).op ≠ 0 → X.part.phys (X.ord.entry i).book ⊆ S →
    LiftedOrd X Y i

theorem live_window {P : PX.Params} {X Y : State L} {S : Finset (Fin L)}
    (hA : Schedule P) (hk : X.k = s+1) (h : LivePieces (P.a X.k) X Y S) :
    LiveWindow P X Y S := by
  intro i hi hn hb
  refine pieces_small (h i hn hb) ?_
  apply (WeakA.mem_selSet_of_mem_sel P hi).2.trans
  rw [PX.Params.b,hk,hA.2.2.1,QPConstEx.aT_succ_succ]
  have := QPConstEx.aT_ge s
  omega

theorem live_copies_pass (P Q : PX.Params) (X Y : GState L)
    (π : I1WPass.Prim X.st) (π' : I1WPass.Prim Y.st)
    (lng : X.st.ord.idx → Prop) (lng' : Y.st.ord.idx → Prop)
    {S : Finset (Fin L)} (h : LiveCopies X.st Y.st S) (ho : LiveWindow P X.st Y.st S)
    (hπ : LivePrim P X.st π)
    (hsel : ∀ i ∈ Weak.sel P X.st, ∀ k, (Y.st.ord.entry k).grade = (X.st.ord.entry i).grade →
      k ∈ FC.short Q Y.st π' lng') :
    LiveCopies (FC.cpassC P X π lng).st (FC.cpassC Q Y π' lng').st S := by
  rintro (a | i) hp hn hs
  · rcases h a hp hn hs with h1 | ⟨b,hb,he,hg⟩
    · exact Or.inl h1
    · exact Or.inr ⟨Sum.inl b,hb,he,hg⟩
  · obtain ⟨k,hg,he⟩ := ho i.1 (QRCLS.short_sub_sel P X.st π lng i.2) (fun hz => hn (hπ.gd _ hz)) hs _ le_rfl
    have hk := hsel i.1 (QRCLS.short_sub_sel P X.st π lng i.2) k hg
    exact Or.inr ⟨Sum.inr ⟨k,hk⟩,⟨_,_,_,_,rfl⟩,he,hg.le⟩

theorem live_pads_pass (P Q : PX.Params) (X Y : GState L)
    (π : I1WPass.Prim X.st) (π' : I1WPass.Prim Y.st)
    (lng : X.st.ord.idx → Prop) (lng' : Y.st.ord.idx → Prop)
    {S : Finset (Fin L)} (h : LivePads X.st Y.st (P.a X.st.k) S)
    (ho : LiveWindow P X.st Y.st S) (hl : P.a X.st.k ≤ P.b X.st.k)
    (hπ : LivePrim P X.st π) (he : Q.b Y.st.k = P.b X.st.k) :
    LivePads (FC.cpassC P X π lng).st (FC.cpassC Q Y π' lng').st (P.b X.st.k) S := by
  rintro (a | i) hp hn hs
  · exact lifted_unselected (Z := Y) Q π' lng' (fun j hj => h a hp hn hs j (hl.trans hj)) he.le
  have hg := (WeakA.mem_selSet_of_mem_sel P (QRCLS.short_sub_sel P X.st π lng i.2)).2
  have hf := ho i.1 (QRCLS.short_sub_sel P X.st π lng i.2) (fun hz => hn (hπ.gd _ hz)) hs
  exact lifted_unselected (Z := Y) Q π' lng' (fun j hj => hf j (hg.le.trans hj)) he.le

end QATests
