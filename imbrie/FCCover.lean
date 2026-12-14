import imbrie.FCC1Cover

/-!
# FCCover · (X2) `TabCoh` preservation for the pass `cpassC` (FC round)

Exports `tabCoh_cpassC` (item C1: `(X2)` is kept by the pass for any primitives and any refusal
predicate), proved in `FCC1Cover`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.FC

open PX.PW

variable {L : ℕ}

/-- **(C1) (X2) is kept by the pass**, any primitives, any refusal predicate. -/
theorem tabCoh_cpassC (P : PX.Params) {Y : GState L} (π : I1WPass.Prim Y.st)
    (lng : Y.st.ord.idx → Prop) {F : PP.Reg} (h : I1TCover.TabCoh Y.st F) :
    I1TCover.TabCoh (cpassC P Y π lng).st F :=
  tabCoh_cpassC_proof P π lng h

end PX.FC
