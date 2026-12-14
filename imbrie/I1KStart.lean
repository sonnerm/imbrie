import imbrie.I1FRun
import imbrie.I1VModel

/-!
# I1KStart: reference helpers for the prefix start

* `atoms_of_ref`, `cores_of_ref`: `atoms` and `cores` after appending mapped atoms to `ref`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1KStart

open I1FRun I1VModel

variable {L : ℕ}

theorem atoms_of_ref {s s' : St L} {l : List (I1FRun.Atom L)} (h : s'.ref = s.ref ++ l.map Item.atom) :
    atoms s' = atoms s ++ l := by
  have e := atoms_append_map s l
  unfold atoms at e ⊢
  rw [h]
  exact e

theorem cores_of_ref {s s' : St L} {l : List (I1FRun.Atom L)} (h : s'.ref = s.ref ++ l.map Item.atom) :
    cores s' = cores s := by
  have e := cores_append_map s l
  unfold cores at e ⊢
  rw [h]
  exact e

end I1KStart
