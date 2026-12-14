import imbrie.GFPassAux
import imbrie.QATestsArmBounds

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX

variable {L : ℕ}
variable {E G U : Finset (Fin L)} {R : Finset (Fin L) → Prop}

/-- The piece containing the outermost point suffices on this side,
provided it meets the guard. -/
theorem outer_piece (he : BeyondGuard E G) (hne : (U ∩ E).Nonempty)
    (h : ∀ x ∈ U ∩ E, ∃ V ⊆ U, x ∈ V ∧ PV.IsIval V ∧ (V ∩ G).Nonempty ∧ R V) :
    ∃ V ⊆ U, PV.IsIval V ∧ (V ∩ G).Nonempty ∧ U ∩ E ⊆ V ∧ R V := by
  rcases he with hE | hE
  · obtain ⟨V,hv,hm,hi,hg,hr⟩ := h _ (Finset.min'_mem _ hne)
    refine ⟨V,hv,hi,hg,?_,hr⟩
    obtain ⟨z,hz⟩ := hg
    obtain ⟨hzv,hzg⟩ := Finset.mem_inter.mp hz
    intro x hx
    exact hi _ _ x hm hzv (Finset.min'_le _ _ hx) (hE x (Finset.mem_inter.mp hx).2 z hzg).le
  obtain ⟨V,hv,hm,hi,hg,hr⟩ := h _ (Finset.max'_mem _ hne)
  refine ⟨V,hv,hi,hg,?_,hr⟩
  obtain ⟨z,hz⟩ := hg
  obtain ⟨hzv,hzg⟩ := Finset.mem_inter.mp hz
  intro x hx
  exact hi _ _ x hzv hm (hE x (Finset.mem_inter.mp hx).2 z hzg).le (Finset.le_max' _ _ hx)

theorem exposed_connector {X : State L} {P : PX.Params}
    (hX : GF.RosterSt P X) {k : X.ord.idx} {b : ShellIx X.aIdx}
    (hb : b ∈ Weak.shells X k) {E G : Finset (Fin X.part.n)} {R : Finset (Fin X.part.n) → Prop}
    (he : BeyondGuard E G) (hne : (Weak.tBook X k b ∩ E).Nonempty)
    (hkg : (X.ord.entry k).book ⊆ G)
    (hR : ∀ z ∈ b.conns, R (X.atom z).book) :
    ∃ V ⊆ Weak.tBook X k b, PV.IsIval V ∧ (V ∩ G).Nonempty ∧
      Weak.tBook X k b ∩ E ⊆ V ∧ R V := by
  refine outer_piece he hne ?_
  intro x hx
  obtain ⟨hxu,hxe⟩ := Finset.mem_inter.mp hx
  have hxk : x ∉ (X.ord.entry k).book := by
    intro h
    rcases he with hE | hE <;> exact lt_irrefl x (hE x hxe x (hkg h))
  obtain ⟨z,hz,hxz⟩ := (I1MSupp.mem_foldr_union _ x b.conns).mp
    ((Finset.mem_union.mp hxu).resolve_left hxk)
  obtain ⟨hp,y,hy⟩ := I1MSupp.conn_meets (hX.ordBk k) (PX.conns_mem hb hz)
  obtain ⟨hyz,hyk⟩ := Finset.mem_inter.mp hy
  refine ⟨(X.atom z).book,?_,hxz,GF.PassAux.posIval P hX z hp,
    ⟨y,Finset.mem_inter.mpr ⟨hyz,hkg hyk⟩⟩,hR z hz⟩
  intro y hy
  exact Finset.mem_union_right _ ((I1MSupp.mem_foldr_union _ y b.conns).mpr ⟨z,hz,hy⟩)

end QATests
