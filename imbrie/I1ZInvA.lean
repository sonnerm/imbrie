import imbrie.I1ZDefs
import imbrie.SBStart

/-! # I1ZInvA · anchor membership for kept roster entries (`rlo_mem`)

Round `i1c`, worker Z1. Log `I1Z_log.md` §Z-4. -/

set_option autoImplicit false

noncomputable section

namespace I1ZInvA

open PX.SB I1ZDefs

theorem rlo_mem (L : ℕ) {x : I1ZRoster.RT L} (h : KeepZ x) :
    rlo x h ∈ (buf x.visit : Finset (Fin L)) :=
  sbhp_buf_nonempty _ (rlo_val x h)

end I1ZInvA
