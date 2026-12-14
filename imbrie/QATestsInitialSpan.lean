import imbrie.QATestsCrowd

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX PX.SB PX.FC

variable {L : ℕ}

theorem first_pos_width {P : PX.Params} {n : Birth.Stage.Numerics} {m : ℤ → Bool}
    {ν : Disorder} {plus : MBL.Config L} (hA : Schedule P)
    (i : (startStYm P n m ν 0 L plus).aIdx)
    (hi : ((startStYm P n m ν 0 L plus).atom i).IsPos) :
    ((startStYm P n m ν 0 L plus).atom i).book.card ≤ 41 := by
  rcases i with i | i
  · obtain ⟨p,x,α,I0,hk⟩ := hi
    cases hk
  let v := I1ZDefs.posRT (sOutYm P m 0 L) i.1
  have hs : v.visit.span < v.deg :=
    (QULn.yRun_span (L := L) (SB.K P) m 0 (SB.K P)).1 _ (List.get_mem _ i.1.1)
  have hu : v.deg ≤ P.a 1 - 1 := by
    rw [show v.deg = (posTermYm P n m ν 0 L i.1).degree from
      (QUSup.pos_metaYm P n m ν 0 L i.1).1]
    exact (Prefix.run_diagonal _ _ _ _ _ _ _ _ _ _ (List.get_mem _
      (Fin.cast (outRelYm P n m ν 0 L).diag.length.symm i.1.1))).2
  rw [hA.2.2.1, QPConstEx.aT_one] at hu
  have hc := QULn.card_buf_le (L := L) v.visit
  change (buf v.visit : Finset (Fin L)).card ≤ 41
  omega

theorem across_ival {S : Finset (Fin L)} (h : PV.IsIval S)
    {x y : Fin L} (hx : x ∈ S) (hy : y ∈ S) :
    x.val + 1 ≤ y.val + S.card := by
  have hsub : Finset.Icc y x ⊆ S := fun i hi => h _ _ i hy hx
    (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  have hc := Finset.card_le_card hsub
  rw [Fin.card_Icc] at hc
  omega

end QATests
