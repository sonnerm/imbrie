import imbrie.QUSvZone
import imbrie.QULhAsg

/-! # QUSvAsg · the booking clauses `GuardSepZ` from METADATA only

Round of 2026-12-07 21:00 (UPDATE 22:25), worker `QUSv`. Log: `imbrie/QU_SV_log.md`.

`QUSvZone.GuardSepZ.of_R` builds `GuardSepZ` from QULb's `GuardSepR`, which also carries the GLOBAL atom and
pending supports `aop`, `pop`: false at a collar defect, so that constructor is not usable there. Here the
constructor from QULh's metadata assignment `QULh.AsgMR` (booking clauses only) and T5's `ClockH`:
**`GuardSepZ.of_asgMR`**. `AsgMR` comes from QULr's `QULr.asgMR_of_agreeA` (after-pass agreement, the reach of
ATOMS only, and (G4) for the pending records: `QUSur.g4_loc`), so the zone route uses neither the pending
half of `QULh.Reach` (false in general, `QU_LR_log.md`) nor any global support. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUSv

open MBL ImbrieModel PX PX.PW PX.RS

variable {L : ℕ}

/-- **`GuardSepZ` from the metadata assignment clauses** (`QULh.AsgMR`) and the register clause
`I1TStep.ClockH` (guards of the clock disjoint, `B ⊆ S`). No support field is asked. -/
theorem GuardSepZ.of_asgMR {P : PX.Params} {Z : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    {V : Finset (Fin L)} (h : QULh.AsgMR P Z bs V) {F : PP.Reg} (hR : I1TStep.ClockH F bs) :
    GuardSepZ P Z bs V :=
  ⟨fun c hc hB hS => (h.asg c hc hB hS).toAsgIn, fun c hc hB => (h.out c hc hB).toAsgIn,
    fun _ _ hne => I1TStep.disj_S hR hne, hR.BS⟩

end QUSv
