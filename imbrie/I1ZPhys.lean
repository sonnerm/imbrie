import imbrie.I1ZDefs

/-! # I1ZPhys · anchor transfer lemmas between `SB` and roster entries (stage Z-3)

Round `i1c`, worker Z1. Log `I1Z_log.md`.

* `lo_eq_rlo`, `keepZ_of`, `anchor_of`: agreement and transfer of anchors along equal visits. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1ZPhys

open ImbrieModel PX.SB I1ZDefs

variable {L : ℕ}

/-- The anchors of `SB` and of the roster agree on equal visits. -/
theorem lo_eq_rlo {x : Prefix.Regular L} (hx : ∃ y : Fin L, (y.val : ℤ) = x.visit.lo) {t : I1ZRoster.RT L}
    (ht : KeepZ t) (h : x.visit = t.visit) : lo x hx = rlo t ht := by
  apply Fin.ext
  have h1 : ((lo x hx).val : ℤ) = x.visit.lo := Classical.choose_spec hx
  have h2 := rlo_val t ht
  rw [h] at h1
  omega

/-- The anchor clause transfers along equal visits. -/
theorem keepZ_of {x : Prefix.Regular L} {t : I1ZRoster.RT L} (h : x.visit = t.visit)
    (hx : ∃ y : Fin L, (y.val : ℤ) = x.visit.lo) : KeepZ t := by
  show ∃ y : Fin L, (y.val : ℤ) = t.visit.lo
  rw [← h]; exact hx

theorem anchor_of {x : Prefix.Regular L} {t : I1ZRoster.RT L} (h : x.visit = t.visit) (ht : KeepZ t) :
    ∃ y : Fin L, (y.val : ℤ) = x.visit.lo := by
  rw [h]; exact ht

end I1ZPhys
