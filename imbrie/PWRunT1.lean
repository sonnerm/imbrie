import imbrie.PWDefs

/-! # PW · T1′ carried invariant along a gated run (`PW_workorder.md` §4)

* `GInv`: the carried invariant (`WellFormed`, `GHist`, `PendWF`, `GradedFinite`, `J10G`). -/

noncomputable section
open scoped Classical

namespace PX.PW

open ImbrieModel

variable {L : ℕ}

/-- The invariants carried along a gated run (2026-12-06: `GHist`, `J10G`). -/
structure GInv (P : Params) (ω : Disorder) (o : ℤ) (Y : GState L) : Prop where
  wf : WellFormed P ω o Y.st
  hist : GHist P ω o Y.st
  pend : PendWF P Y
  gf : Y.st.GradedFinite
  j10g : J10G P Y

end PX.PW
