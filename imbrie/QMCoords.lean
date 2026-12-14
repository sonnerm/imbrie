import imbrie.CDOwners

/-!
# QMCoords: the coordinates of a key's box

Cores of `imbrie/machine_readout_run.md` at `17a2a67`: §2.1 (line 85, "block `x` := the three
coordinates `(x, 0), (x, 1), (x, 2)`"; line 88, "The coordinates of a key := the blocks `x ∈ box e`").

* `coords e := {(x, c) | x ∈ box e}` (all three coordinates of the sites of the box).
* `disjoint_coords`: `Disjoint (box e) (box e') → Disjoint (coords e) (coords e')`.
-/

set_option autoImplicit false

open ImbrieModel.CD

namespace QMCoords

/-- The coordinates of a key: field `(x, 0)`, transverse field `(x, 1)` and bond `(x, 2)` (coupling
`x` and `x + 1`) of every site `x` of `box e`. -/
def coords (e : Key) : Set (ℤ × Fin 3) := {k | k.1 ∈ box e}

theorem disjoint_coords {e e' : Key} (h : Disjoint (box e) (box e')) :
    Disjoint (coords e) (coords e') :=
  Set.disjoint_left.mpr fun _ hk hk' => Finset.disjoint_left.mp h hk hk'

end QMCoords
