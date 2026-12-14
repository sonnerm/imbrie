import imbrie.I1QNat
import imbrie.I1QOver

/-! # I1QRZ · selected records and their renaming (stage Q-2)

Round `i1c`, worker Z3. Log `I1Q_log.md` §Q-2.

Shared definitions for selected records (`SelT`) and their renaming across two related states
(`eSel`), used by `I1JRZ`, `I1JIso`, `I1RP*`, `QLWords`, `QUZcWords`, and `QPMRCPassIso`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1QRZ

open PX I1QOver I1QNat

variable {L : ℕ}

/-! ## Within one state -/

section One
variable (P : Params) (X : State L)

/-- Selected records. -/
abbrev SelT : Type := {i : X.ord.idx // i ∈ Weak.sel P X}

end One

/-! ## Across two related states -/

section Cross
variable {Pt : Partition L} {P P' : Params} {W W' : GOver L Pt}

/-- The selected records, renamed. -/
def eSel (e : RIsoO W W') (hm : SameMeta P P') : SelT P W.gs.st ≃ SelT P' W'.gs.st :=
  Equiv.subtypeEquiv e.eo fun i => (sel_iff e hm i).symm

end Cross

end I1QRZ
