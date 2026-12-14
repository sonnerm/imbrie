import imbrie.QATestsArmPrepared

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX PX.PW

variable {L : ℕ} {X Y : GState L} {Z : Partition L} {Q : PX.Params} {I : Finset (Fin L)}
    {T G : Finset (Fin Z.n)} {b : ℕ}

theorem prepare_passive {d : ℕ} {B : Finset (Fin X.st.part.n)}
    (h : Prepared X.st.part Y Z I T G b d B) (hb : Q.b Y.st.k ≤ b) (π' : I1WPass.Prim Y.st) :
    Prepared X.st.part (FC.cpassC Q Y π' (I1JPass.IsLongF Q Y.st)) Z I T G b d B := by
  rcases h with ⟨hd,hav⟩ | h
  · exact Or.inl ⟨hd,fun g hg => available_pass Q Y π' (I1JPass.IsLongF Q Y.st)
      (hb.trans (hd.trans hg)) (hav g hg)⟩
  exact Or.inr (balance_map h fun K _ k hk hl =>
    lifted_unselected (Z := Y) Q π' (I1JPass.IsLongF Q Y.st) hl (hb.trans hk))

end QATests
