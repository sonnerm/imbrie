import imbrie.I1RLDefs

/-! # Ordinary and pending weight by anchor and grade in the pass interval -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX.PW I1RLDefs

namespace QAProtected

structure Inventory {L : ℕ} (Y : GState L) (V : Finset (Fin L)) (C D : ℝ) : Prop where
  ord : ∀ (z : Fin L) (m : ℕ) (s : Finset Y.st.ord.idx),
    (∀ i ∈ s, oSupp Y i ⊆ V ∧ (Y.st.ord.entry i).anchor = z ∧ (Y.st.ord.entry i).grade = m) →
    ∑ i ∈ s, |(Y.st.ord.entry i).weight| ≤ C * D ^ m
  pend : ∀ (z : Fin L) (m : ℕ) (s : Finset Y.st.pend.idx),
    (∀ i ∈ s, pSupp Y i ⊆ V ∧ (Y.st.pend.entry i).anchor = z ∧ (Y.st.pend.entry i).grade = m) →
    ∑ i ∈ s, |(Y.st.pend.entry i).weight| ≤ C * D ^ m

end QAProtected
