import imbrie.FCPass

set_option autoImplicit false

noncomputable section

namespace QATests

open PX

variable {L : ℕ}

theorem residual_seed_book {P : PX.Params} {X : State L} {π : I1WPass.Prim X}
    {lng : X.ord.idx → Prop} (w : FC.RWord P X π lng) :
    FC.sBook P X π lng w.1.2.1.1 = Weak.base X w.1.2.1.1.1.1 := by
  obtain ⟨⟨m,⟨⟨⟨⟨i,κ⟩,hv⟩,a⟩,hr⟩⟩,hk⟩ := w
  cases κ <;> first | rfl | exact False.elim (hk rfl)

end QATests
