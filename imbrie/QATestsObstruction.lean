import imbrie.QATestsGuard

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX PX.PW

variable {L : ℕ}

/-- The physical support of a booking survives any coarsening that
still refines the final witness. -/
theorem carried_coarsen {Z W : GState L} {R : PP.Reg}
    (hr : Z.st.part.Refines W.st.part) (hok : I1TAdm.StoredOK W.st R)
    {X : Partition L} {B : Finset (Fin X.n)} (hc : Carried W R (X.phys B)) :
    Carried W R (Z.st.part.phys (X.rebook Z.st.part B)) :=
  carried_cells (Z := Z) hr hok hc (fun _ h => (Finset.mem_filter.mp h).2)

end QATests
