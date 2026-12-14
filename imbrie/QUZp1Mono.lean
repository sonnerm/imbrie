import imbrie.QUZp1Shell
import imbrie.QUZf
import imbrie.I1WRun

/-! # QUZp1Mono · C1 (monotonicity of the zone bundle) and C2 (the completed primitives in the zone)

Block `QUZp1` of D2 (`QU_PLAN_COLLAR.md` §4 C1, C2); log `imbrie/QU_ZP1_log.md`.

* **C1** `ZC.anti`: every field of `ZC` is antitone in the zone (pattern `QUSv.ZInv.anti`); with it,
  `ZC.cellInt` (the bundle at the cellular interior), `cellInt_idem` (the cellular interior is a union
  of cells: `cellInt (cellInt Z X) X = cellInt Z X`).
* **C2** for `π = I1WTRun.compPrimT par P x.F x.gt x.Y.st`:
  `gd_in` (a record booked inside the zone, gate one at the cores meeting its booking: `π.gd i` is the
  pinching, F4), `gd_out` (every record: `π.gd i` acts on its booking plus the sites off the cellular
  interior, F5 as repaired), `A_out` (every admissible shell, union form, C3), `A_in` (a record booked
  inside the zone: exact, upstream `I1MSupp.shellS_supp`), `A_comm` (upstream `commute_shellS`, no
  support hypothesis). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZ

open MBL Matrix ImbrieModel PX PX.PW I1WRun

variable {L : ℕ}

/-! ## C1 -/

theorem SuppZ.anti {Z Z' N : Finset (Fin L)} {A : Op L} (h : SuppZ Z N A) (hZ : Z' ⊆ Z) :
    SuppZ Z' N A :=
  ⟨h.1.mono (union_subset_union subset_rfl (compl_subset_compl.2 hZ)), fun hN => h.2 (hN.trans hZ)⟩

theorem FAZ.anti {Z Z' : Finset (Fin L)} {X : State L} (h : FAZ Z X) (hZ : Z' ⊆ Z) : FAZ Z' X :=
  fun c => (h c).anti hZ

/-- **C1: the zone bundle is antitone in the zone.** -/
theorem ZC.anti {Z Z' : Finset (Fin L)} {x : WSt L} (h : ZC Z x) (hZ : Z' ⊆ Z) : ZC Z' x where
  s := h.s.anti hZ
  fa := h.fa.anti hZ
  dg := fun j hj => h.dg j (hj.trans hZ)
  j5 := ⟨fun j src i hk hi hout => h.j5.ord j src i hk (hi.trans hZ) hout,
    fun j src q hk hq hout => h.j5.pend j src q hk (hq.trans hZ) hout⟩
  tab := fun Pc hPc hg => h.tab Pc hPc (hg.trans hZ)
  gap := fun Pc hPc hg => h.gap Pc hPc (hg.trans hZ)
  fr := fun c hc => h.fr c (hc.trans hZ)

/-- The bundle at the cellular interior of its zone. -/
theorem ZC.cellInt {Z : Finset (Fin L)} {x : WSt L} (h : ZC Z x) : ZC (cellInt Z x.Y.st) x :=
  h.anti F.cellInt_sub

/-- **The cellular interior is a union of cells.** -/
theorem cellInt_idem (Z : Finset (Fin L)) (X : State L) : cellInt (cellInt Z X) X = cellInt Z X := by
  apply Finset.Subset.antisymm F.cellInt_sub
  intro y hy
  rw [F.mem_cellInt]
  intro z hz
  rw [F.mem_cellInt]
  have e : X.part.cellOf z = X.part.cellOf y := X.part.cellOf_eq hz
  rw [e]
  exact (F.mem_cellInt.1 hy)

/-! ## C2 -/

section C2
variable (par : I1FRun.Params) (P : Params) {Z : Finset (Fin L)} {x : WSt L}

/-- **C2, exact half (F4)**: the completed split of a record booked inside the zone is its pinching,
given gate one at the cores meeting its booking. -/
theorem gd_in (h : ZC Z x) (hr : RegF x) {i : x.Y.st.ord.idx}
    (hi : x.Y.st.part.phys (x.Y.st.ord.entry i).book ⊆ Z)
    (h1 : ∀ c ∈ I1WPrim.coreUnits (L := L) x.F x.gt,
      (c.1 ∩ x.Y.st.part.phys (x.Y.st.ord.entry i).book).Nonempty → c.2 = 1) :
    (I1WTRun.compPrimT par P x.F x.gt x.Y.st).gd i = PX.pinch (x.Y.st.ord.entry i).op :=
  splitT_localZ par h hr _ hi (h.s.ordIn i hi) h1

/-- The record acts on its booking plus the sites off the cellular interior. -/
theorem ord_suppC (h : ZC Z x) (i : x.Y.st.ord.idx) :
    MFI.SupportedOn (x.Y.st.part.phys (x.Y.st.ord.entry i).book ∪ (cellInt Z x.Y.st)ᶜ)
      (x.Y.st.ord.entry i).op :=
  (h.s.ord i).mono (union_subset_union subset_rfl (compl_subset_compl.2 F.cellInt_sub))

/-- **C2, outer half (F5 repaired)**: the completed split of every record acts on its booking plus the
sites off the cellular interior of the zone. -/
theorem gd_out (h : ZC Z x) (hr : RegF x) (i : x.Y.st.ord.idx) :
    MFI.SupportedOn (x.Y.st.part.phys (x.Y.st.ord.entry i).book ∪ (cellInt Z x.Y.st)ᶜ)
      ((I1WTRun.compPrimT par P x.F x.gt x.Y.st).gd i) :=
  splitT_suppZ par h hr _ (ord_suppC h i)

/-- **C2/C3, outer half of the shells (union form)**. -/
theorem A_out (h : ZC Z x) {i : x.Y.st.ord.idx} {t : ShellIx x.Y.st.aIdx}
    (ht : t ∈ Weak.shells x.Y.st i) (hbk : x.Y.st.part.IsBooking (x.Y.st.ord.entry i).book)
    (hpos : I1MSupp.PosIval x.Y.st) :
    MFI.SupportedOn (x.Y.st.part.phys (Weak.tBook x.Y.st i t) ∪ (cellInt Z x.Y.st)ᶜ)
      ((I1WTRun.compPrimT par P x.F x.gt x.Y.st).A i t) :=
  shellS_suppZ P _ ht hbk (fun j hj => hpos j (I1MSupp.conn_meets hbk (PX.conns_mem ht hj)).1)
    (ord_suppC h i)

/-- **C2, exact half of the shells**: a record booked inside the zone has its admissible shells on their
shell bookings (upstream `I1MSupp.shellS_supp`). -/
theorem A_in (h : ZC Z x) {i : x.Y.st.ord.idx} {t : ShellIx x.Y.st.aIdx}
    (ht : t ∈ Weak.shells x.Y.st i) (hbk : x.Y.st.part.IsBooking (x.Y.st.ord.entry i).book)
    (hpos : I1MSupp.PosIval x.Y.st) (hi : x.Y.st.part.phys (x.Y.st.ord.entry i).book ⊆ Z) :
    MFI.SupportedOn (x.Y.st.part.phys (Weak.tBook x.Y.st i t))
      ((I1WTRun.compPrimT par P x.F x.gt x.Y.st).A i t) :=
  I1MSupp.shellS_supp P _ t hbk (h.s.ordIn i hi)
    (fun j hj => hpos j (I1MSupp.conn_meets hbk (PX.conns_mem ht hj)).1)

/-- **C2, commutation of the shells** (upstream, no support hypothesis). -/
theorem A_comm (i : x.Y.st.ord.idx) (t : ShellIx x.Y.st.aIdx) {d : Op L} (hd : d.IsDiag)
    (hEC : ShellA.EC d (Weak.goff x.Y.st i)) :
    Commute d ((I1WTRun.compPrimT par P x.F x.gt x.Y.st).A i t) :=
  I1MSupp.commute_shellS P _ i t hd hEC

end C2

end QUZ
