import imbrie.QAEncoderProtectedPatch

/-! # Simultaneously matching both exterior intervals, leaving high grades unchanged -/

set_option autoImplicit false
noncomputable section
open PX.PW

namespace QAProtected

namespace Reorder
variable {L : ℕ} {Z Y : GState L} {K V : Finset (Fin L)}

structure GoodOn (E : I1RLDefs.LocIso (QUNear.UL L) Z Y)
    (hn : ∀ q, (Z.ori q).I.Nonempty) (hn' : ∀ q, (Y.ori q).I.Nonempty)
    (K : Finset (Fin L)) (m : ℕ) (f : Reorder Y) : Prop where
  high : f.Fixes m
  away : ∀ q, ¬ I1RLDefs.pSupp Y q ⊆ K → f.perm q = q
  support : ∀ q, I1RLDefs.pSupp Y (f.perm q) = I1RLDefs.pSupp Y q
  low : ∀ q, I1RLDefs.pSupp Z q ⊆ K → (Z.st.pend.entry q).grade < m →
    (Y.st.pend.entry (f.perm (QUNear.epU E hn hn' q))).op = (Z.st.pend.entry q).op

variable (E : I1RLDefs.LocIso (QUNear.UL L) Z Y)
    (hn : ∀ q, (Z.ori q).I.Nonempty) (hn' : ∀ q, (Y.ori q).I.Nonempty)

theorem one_side (m : ℕ) (h : K.Nonempty → QLRun.LocEq K Z Y) :
    ∃ f : Reorder Y, GoodOn E hn hn' K m f := by
  by_cases hk : K.Nonempty
  · obtain ⟨A,hA⟩ := h hk
    exact ⟨adjust E A m, patch_fixes _ _,fun _ => patch_out _,patch_support _ _,
      fun q hq hl => adjust_in E hn hn' A hA q hq hl⟩
  · refine ⟨refl Y,fun _ _ => rfl, fun _ _ => rfl,fun _ => rfl,?_⟩
    intro q hq
    exact False.elim (hk ⟨_,hq (I1RLDefs.anchor_mem_pSupp Z q)⟩)

theorem two_sides (m : ℕ) (hd : Disjoint K V)
    (hk : K.Nonempty → QLRun.LocEq K Z Y) (hv : V.Nonempty → QLRun.LocEq V Z Y) :
    ∃ f : Reorder Y, f.Fixes m ∧ ∀ q,
      (I1RLDefs.pSupp Z q ⊆ K ∨ I1RLDefs.pSupp Z q ⊆ V) → (Z.st.pend.entry q).grade < m →
      (Y.st.pend.entry (f.perm (QUNear.epU E hn hn' q))).op = (Z.st.pend.entry q).op := by
  obtain ⟨f,hf⟩ := one_side E hn hn' m hk
  obtain ⟨g,hg⟩ := one_side E hn hn' m hv
  refine ⟨f.trans g,?_,?_⟩
  · intro q hq
    change g.perm (f.perm q) = q
    rw [hf.high q hq,hg.high q hq]
  · intro q hq hl
    let w := QUNear.epU E hn hn' q
    have he : I1RLDefs.pSupp Y w = I1RLDefs.pSupp Z q :=
      E.pSupp_ep ⟨q,Finset.subset_univ _,hn q⟩
    change (Y.st.pend.entry (g.perm (f.perm w))).op = _
    rcases hq with hq|hq
    · have ha : ¬I1RLDefs.pSupp Y (f.perm w) ⊆ V := by
        rw [hf.support,he]
        exact fun hh => Finset.disjoint_left.mp hd (hq (I1RLDefs.anchor_mem_pSupp Z q))
          (hh (I1RLDefs.anchor_mem_pSupp Z q))
      rw [hg.away _ ha]
      exact hf.low q hq hl
    · have ha : ¬I1RLDefs.pSupp Y w ⊆ K := by
        rw [he]
        exact fun hh => Finset.disjoint_left.mp hd (hh (I1RLDefs.anchor_mem_pSupp Z q))
          (hq (I1RLDefs.anchor_mem_pSupp Z q))
      rw [hf.away _ ha]
      exact hg.low q hq hl

end Reorder
end QAProtected
