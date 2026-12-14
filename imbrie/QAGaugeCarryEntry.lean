import imbrie.QAGaugePositive
import imbrie.QFEgLd

/-! # Low grades come from records which survived the preceding birth

Keep only the information entering the two envelopes. A record in
the interior of the next zone has its previous name in the larger
zone. This uses both rebookings of a pending record.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW
namespace QAGauge.Track

variable {L : ℕ} {Z : GState L} {P : Params} {V U : Finset (Fin L)} {p : ℕ} {x : ℤ}

structure Entry (L : ℕ) where
  site : ℤ
  grade : ℕ
  weight : ℝ
  sites : Finset (Fin L)

abbrev Name (Z : GState L) := Z.st.aIdx ⊕ Z.st.pend.idx

def info (Z : GState L) : Name Z → Entry L
  | .inl i => ⟨anchor (Z.st.atom i),(Z.st.atom i).grade,(Z.st.atom i).weight,
      I1RLDefs.kindSupp (Z.st.atom i).kind⟩
  | .inr q => ⟨(Z.st.pend.entry q).anchor.val,(Z.st.pend.entry q).grade,
      (Z.st.pend.entry q).weight,{(Z.st.pend.entry q).anchor}⟩

def eligible (V : Finset (Fin L)) (Z : GState L) : Name Z → Prop
  | .inl i => (Z.st.atom i).IsPos ∧ I1RLDefs.aSupp Z i ⊆ V
  | .inr q => (Z.ori q).I.Nonempty ∧ I1RLDefs.pSupp Z q ⊆ V

def atGrade (V : Finset (Fin L)) (Z : GState L) (x : ℤ) (p : ℕ) (i : Name Z) : Prop :=
  eligible V Z i ∧ ((info Z i).site,(info Z i).grade) = (x,p)

abbrev Keep (g : GData Z) := {i // g.asgA i = none} ⊕ g.Stay

def oldName (g : GData Z) : Keep g → Name Z
  | .inl i => .inl i.1
  | .inr q => .inr q.1

theorem old_injective (g : GData Z) : Function.Injective (oldName g) := by
  rintro (i|q) (i'|q') h
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))

section Move

variable (P : Params) (g : GData Z) (cn : g.tIdx → Bool)
  (π : I1WPass.Prim (QUO2aRun.outR g cn).st) (lng : (QUO2aRun.outR g cn).st.ord.idx → Prop)
local notation "B" => QUO2aRun.outR g cn
local notation "Y" => FC.cpassC P B π lng

def newName : Keep g → Name Y
  | .inl i => .inl (.inl (.inl i))
  | .inr q => .inr (.inl (.inl q))

theorem same_info (i : Keep g) : info Y (newName P g cn π lng i) = info Z (oldName g i) := by
  cases i <;> rfl

theorem old_of_low (hp : p < min (P.a (B).st.k) (P.ashell (B).st.k))
    (i : Name Y) (hi : atGrade V Y x p i) : ∃ k : Keep g, newName P g cn π lng k = i := by
  have he := (Prod.mk.inj hi.2).2
  rcases i with ((i|τ)|i) | ((q|n)|z)
  · exact ⟨.inl i,rfl⟩
  · obtain ⟨p,s,α,I,hk⟩ := hi.1.1
    cases (QFEgLd.outAtom_inr_kind g cn τ).symm.trans hk
  · have hs := (WeakA.mem_selSet_of_mem_sel P (Finset.mem_filter.1 i.2).1).1
    exact False.elim ((hp.trans_le ((min_le_left ..).trans hs)).ne he.symm)
  · exact ⟨.inr q,rfl⟩
  · exact False.elim ((hp.trans_le (QPD8b.newGrade_ge P B π lng n)).ne he.symm)
  · have hs := QPD8b.a_le_of_sel P (B).st z.2.1.1.2.1
    exact False.elim ((hp.trans_le ((min_le_left ..).trans (hs.trans (Nat.le_add_right _ _)))).ne he.symm)

theorem back (hu : U ⊆ V)
    (ho : ∀ q : g.Stay, ((B).ori q).I = (Z.ori q.1).I)
    (k : Keep g) (h : atGrade U Y x p (newName P g cn π lng k)) :
    atGrade V Z x p (oldName g k) := by
  refine ⟨?_,by rw [← same_info P g cn π lng k]; exact h.2⟩
  rcases k with i|q
  · have hi : eligible U B (.inl (.inl i)) := h.1
    exact ⟨hi.1,(Finset.union_subset_union (Z.st.part.phys_subset_rebook g.part _)
      (Finset.Subset.refl _)).trans (hi.2.trans hu)⟩
  · have hq : eligible U B (.inr q) := h.1
    refine ⟨by rw [← ho]; exact hq.1,Finset.Subset.trans ?_ (hq.2.trans hu)⟩
    unfold I1RLDefs.pSupp
    rw [ho]
    exact Finset.insert_subset_insert _ (Finset.union_subset_union (Finset.union_subset_union
      (Z.st.part.phys_subset_rebook g.part _) (Z.st.part.phys_subset_rebook g.part _))
      (Finset.Subset.refl _))

end Move
end QAGauge.Track
