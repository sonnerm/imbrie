import imbrie.I1FRun
import imbrie.I1OpPhys
import imbrie.PWDefs

/-!
# I1FModel: bare field identification and physical value shorthand

* `bareTerm_field`: the bare fields of the Lean state, `PX.bareTerm ω o (inl i)`, are the bare atoms
  `bareVal h_i {i}` of the interface (constructor `Run.init`).
* `phys`: the physical value `S^* F S` (`I1OpPhys.phys`; `formal_run.md` 3.1) of an operator of a
  concrete state `Y`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1FModel

open MBL Matrix ImbrieModel PX PX.PW I1FRun

variable {L : ℕ}

/-! ## The bare fields -/

/-- The bare field `h_i Z_i` of the Lean state is the bare atom `bareVal h_i {i}` of the
interface. -/
theorem bareTerm_field (ω : Disorder) (o : ℤ) (i : Fin L) :
    bareTerm ω o (.inl i) = bareVal (field ω (o + (i.val : ℤ))) (bareSites (L := L) (.inl i)) := by
  ext s t
  simp only [bareTerm, bareVal, I1FEmbZ.zprod, bareSites, Matrix.smul_apply, diagonal_apply,
    Finset.prod_singleton, spinSign, smul_eq_mul]
  split_ifs <;> simp_all

/-! ## Physical value shorthand -/

/-- The physical value of an operator of the Lean state `Y` (`formal_run.md` 3.1: `Φ = S^* F S`). -/
abbrev phys (Y : GState L) (F : Op L) : Op L := I1OpPhys.phys Y.st F

end I1FModel
