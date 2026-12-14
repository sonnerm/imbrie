import imbrie.FCPass
import imbrie.I1TCover

/-!
# FCC1Cover · C1: table coherence for the pass `cpassC` (FC round)

Port of `I1TPass.tabCoh_cpassZ` with `IsLong` replaced by an arbitrary refusal predicate `lng`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.FC

open PX.PW I1TCover

variable {L : ℕ}

/-! ## The pass changes no table -/

theorem not_isTabOf_inr_C {P : PX.Params} {Y : GState L} {π : I1WPass.Prim Y.st}
    {lng : Y.st.ord.idx → Prop} (i : {i // i ∈ short P Y.st π lng}) (K : Finset (Fin L)) :
    ¬ IsTabOf (cpassC P Y π lng).st (Sum.inr i) K := by
  rintro ⟨ρ, hρ⟩
  cases hρ

theorem tabCoh_cpassC_proof (P : PX.Params) {Y : GState L} (π : I1WPass.Prim Y.st)
    (lng : Y.st.ord.idx → Prop) {F : PP.Reg} (h : TabCoh Y.st F) :
    TabCoh (cpassC P Y π lng).st F := by
  refine ⟨?_, ?_, ?_⟩
  · intro x K ρ hx
    rcases x with j | i
    · exact h.reg j K ρ hx
    · exact absurd ⟨ρ, hx⟩ (not_isTabOf_inr_C i K)
  · intro Pc hPc hne
    obtain ⟨j, hj⟩ := h.ex Pc hPc hne
    exact ⟨Sum.inl j, hj⟩
  · intro x x' K hx hx'
    rcases x with j | i
    · rcases x' with j' | i'
      · rw [h.uniq j j' K hx hx']
      · exact absurd hx' (not_isTabOf_inr_C i' K)
    · exact absurd hx (not_isTabOf_inr_C i K)

end PX.FC
