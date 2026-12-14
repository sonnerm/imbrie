import imbrie.QATestsSplitSeed

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX

variable {L : ℕ}

theorem exact_split_rebook {X X' : Partition L} {Y : State L}
    {b d : ℕ} {B : Finset (Fin X.n)} (hr : X'.Refines Y.part)
    (h : Lifted X Y d B) :
    Pieces X' Y b d (X.rebook X' B) := by
  left
  intro g hg
  obtain ⟨i,hi,hb⟩ := h g hg
  exact ⟨i,hi,hb.trans (rebook_trans X hr B).symm⟩

end QATests
