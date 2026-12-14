import imbrie.QCIso
import imbrie.QUMRunBase
import imbrie.I1OpStep
import imbrie.QCInv
import imbrie.QUO2aRun

/-! # QCIsoSk · `LowStay` and `PendOff` are skeleton properties (value-free)

`QUMRun.GIso Y Y'` (`QUMRunBase`): a skeleton isomorphism of two states: equivalences of the index types along
which the clock, the partition, the grades, the bookings, the extents, the origin intervals and the liveness of
the origins agree. Operators are NOT part of it.

* `covered_iso`, `lowStay_iso`, `extent_iso`: `QCInv.Covered`, `QCInv.LowStay` and the extent
  `phys (base q)` of a pending record are read on the skeleton.
* **`pendOff_iso`**: `QCIso.PendOff` (the value-free form: ALL `LowStay` records) holds at `Y'` iff it holds
  at `Y`. So it can be transported between two points whose states are skeleton-isomorphic.
* `pendOffNz_of_iso`: `PendOff` at `Y` gives `PendOffNz` at `Y'` (what `QCIso.pendIsoT_of_off` consumes).
* NOT transported: `QCIso.PendOffNz` and `QCIso.IsoAt`. They speak of the records with `op ≠ 0`, and which
  records are nonzero is not a skeleton datum (the flag `nz` of an origin is `decide (R_g ≠ 0)`,
  `RS.seedOf`, `FC.passGeo`). Isolation (`QCIso.isoBirth_run`) gives `PendOffNz` at ONE sample; it gives
  `PendOff` there only for the records whose origin is nonzero at creation AT THAT SAMPLE.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS

namespace QCIsoSk
open I1OpStep QCInv QCIso QUMRun QUO2aRun

variable {L : ℕ} {Y Y' : GState L}

/-- Covering is read on the skeleton. -/
theorem covered_iso (σ : GIso Y Y') (bs : List Trip) (q : Y.st.pend.idx) :
    Covered Y' bs (σ.ep q) ↔ Covered Y bs q := by
  unfold Covered GState.ori
  rw [σ.plive, σ.pI]

/-- `LowStay` is read on the skeleton. -/
theorem lowStay_iso (σ : GIso Y Y') (P : PX.Params) (bs : List Trip) (q : Y.st.pend.idx) :
    LowStay P Y' bs (σ.ep q) ↔ LowStay P Y bs q := by
  unfold LowStay
  rw [covered_iso σ, σ.pgrade, σ.hk]

/-- The extent of a pending record is read on the skeleton. -/
theorem extent_iso (σ : GIso Y Y') (q : Y.st.pend.idx) :
    Y'.st.part.phys (Y'.st.pend.entry (σ.ep q)).base =
      Y.st.part.phys (Y.st.pend.entry q).base := by
  rw [σ.pbase, phys_mapB]

/-- **`PendOff` is a skeleton property.** -/
theorem pendOff_iso (σ : GIso Y Y') (P : PX.Params) (bs : List Trip) (X : TIx L bs → Finset (Fin L)) :
    PendOff P Y' bs X ↔ PendOff P Y bs X := by
  constructor
  · intro h q hq τ
    have h1 := h (σ.ep q) ((lowStay_iso σ P bs q).2 hq) τ
    rw [extent_iso σ] at h1
    exact h1
  · intro h q' hq' τ
    obtain ⟨q, rfl⟩ := σ.ep.surjective q'
    rw [extent_iso σ]
    exact h q ((lowStay_iso σ P bs q).1 hq') τ

/-- `PendOff` at one state gives `PendOffNz` at every skeleton-isomorphic state. -/
theorem pendOffNz_of_iso (σ : GIso Y Y') (P : PX.Params) (bs : List Trip) (X : TIx L bs → Finset (Fin L))
    (h : PendOff P Y bs X) : PendOffNz P Y' bs X :=
  ((pendOff_iso σ P bs X).2 h).nz

end QCIsoSk
