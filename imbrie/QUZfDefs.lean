import imbrie.QUSvZone
import imbrie.QUGSepWit
import imbrie.I1FTens
import imbrie.I1TCover
import imbrie.I1H5Core
import imbrie.I1WRun

/-! # QUZfDefs · the zone-form frame clauses, the zeroed surrogate, the bundle `ZC` (D2, block `QUZf`)

Paper plan `imbrie/QU_PLAN_COLLAR.md` §3; log `imbrie/QU_ZF_log.md`.

The operator clause `opIn` at clocks `≥ 1` is replaced by a ZONE invariant: every clause that upstream
states globally (supports, (F-a), (F-c), (J5), (X2) for tables, the gap clause, (H-1)) is stated only for
the items, cells and cores that lie inside a zone `Z`; outside `Z` an item may act on the sites off `Z`
as well (`QUSv.ZInv`). This file holds the definitions:

* `SuppZ Z N A`: `A` acts on `N ∪ Zᶜ`, and on `N` itself when `N ⊆ Z` (the shape of `QUSv.ZInv`);
* `FAZ` ((F-a) in zone form), `DiagZ` ((F-c) for atoms booked inside `Z`), `J5Z` ((J5) for records booked
  inside `Z`), `TabLocZ` ((X2) of the tables at cores whose guard lies in `Z`), `GapZ` (the gap clause at
  those cores), `CellFrame`, `FrameZ` ((H-1) cell by cell, for cells inside `Z`);
* `zero Z X`, **the zeroed surrogate**: same index types and metadata, gates of the cells not inside `Z`
  replaced by `1`, operators of the items not booked inside `Z` replaced by `0`;
* `CellIn`, `gtZ` (the surrogate's gate table: the gate `χ` is kept at a core iff EVERY CELL meeting its
  guard lies in `Z`; deviation from the plan, which keeps it iff the guard lies in `Z`; see the log, §2);
* `ZC Z x`, **the zone bundle** carried along the completed local run;
* `zonePass1` (the zone after the pass, with a one-site pad);
* `cellInt Z X` (the cellular interior of `Z`: the sites whose cell lies in `Z`; NEW, needed to repair
  F5, see `QUZfSplit`);
* `RegF x`, the register and global facts the F-lemmas use (NEW: the plan lists them as "register
  facts", `hreg`): Hermiticity, (F-b) at free sites, `RegDisj`, `RegOrd`, guards inside cells, (K3),
  `QUGSep.TabBook`, `I1TAdm.StoredOK`. All of them hold along any admissible completed run with no
  operator clause; at the start they hold trivially (`QUZfStart`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZ

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1FTens I1TCover I1H5Core I1WRun

variable {L : ℕ}

/-! ## 1. Zone form of the support and frame clauses -/

/-- **Zone form of a support statement**: `A` acts on `N ∪ Zᶜ`, and on `N` itself when `N ⊆ Z`. -/
def SuppZ (Z N : Finset (Fin L)) (A : Op L) : Prop :=
  MFI.SupportedOn (N ∪ Zᶜ) A ∧ (N ⊆ Z → MFI.SupportedOn N A)

/-- **(F-a) in zone form** (`I1VFrame.FA` is the case `Z = univ`, `FAZ_univ_iff`). -/
def FAZ (Z : Finset (Fin L)) (X : PX.State L) : Prop :=
  ∀ c, SuppZ Z (X.part.cell c) (X.gate c : Op L)

/-- **(F-c) in the zone**: the atoms booked inside the zone are diagonal. -/
def DiagZ (Z : Finset (Fin L)) (X : PX.State L) : Prop :=
  ∀ j, X.part.phys (X.atom j).book ⊆ Z → (X.atom j).op.IsDiag

/-- **(J5) in the zone**: the clauses `j5o`, `j5p` of `I1MPass.SInv` for the records (ordinary and
pending) booked inside the zone. -/
structure J5Z (Z : Finset (Fin L)) (X : PX.State L) : Prop where
  ord : ∀ j src i, (X.atom j).kind = .bare src → X.part.phys (X.ord.entry i).book ⊆ Z →
    ¬ PX.bareSites src ⊆ X.part.phys (X.ord.entry i).book → Commute (X.atom j).op (X.ord.entry i).op
  pend : ∀ j src q, (X.atom j).kind = .bare src → X.part.phys (X.pend.entry q).base ⊆ Z →
    ¬ PX.bareSites src ⊆ X.part.phys (X.pend.entry q).base → Commute (X.atom j).op (X.pend.entry q).op

/-- **`DT.TabLoc` in the zone**: the working table of every register core meeting `Λ` whose guard lies
in the zone acts on (the clip of) that guard. -/
def TabLocZ (Z : Finset (Fin L)) (X : PX.State L) (F : PP.Reg) : Prop :=
  ∀ Pc ∈ regIn (L := L) F, clip L Pc.guard ⊆ Z → Loc (clip L Pc.guard) (PX.DT.wtab X (clip L Pc.iv))

/-- **`DT.GapInv` in the zone**: the gap clause at the register cores whose guard lies in the zone. -/
def GapZ (Z : Finset (Fin L)) (X : PX.State L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ) : Prop :=
  ∀ Pc ∈ regIn (L := L) F, clip L Pc.guard ⊆ Z → (gt Pc.iv).1 ≠ 0 → (gt Pc.iv).2 ≠ 0 ∧
    ∀ z z' : Config L, (∀ i, i ∉ clip L Pc.iv → z i = z' i) → z ≠ z' →
      |(gt Pc.iv).2| < |(PX.DT.wtab X (clip L Pc.iv) z z).re - (PX.DT.wtab X (clip L Pc.iv) z' z').re|

/-- **(H-1) cell by cell**: the gate of the cell `c` is an ordered product of placed rotations
(`I1H5Core.ListOK`) whose guards lie inside the cell. -/
def CellFrame (X : PX.State L) (R : PP.Reg) (c : Fin X.part.n) : Prop :=
  ∃ l : List (Fac L), (X.gate c : Op L) = (l.map Fac.U).prod ∧ ListOK R l ∧
    ∀ f ∈ l, clip L f.S ⊆ X.part.cell c

/-- **(H-1) in the zone**: every cell inside the zone carries a cell frame. -/
def FrameZ (Z : Finset (Fin L)) (X : PX.State L) (R : PP.Reg) : Prop :=
  ∀ c, X.part.cell c ⊆ Z → CellFrame X R c

/-! ## 2. The zeroed surrogate -/

/-- **The zeroed surrogate** of a state at the zone `Z`: the same index types, partition, kinds,
bookings and metadata; the gates of the cells not inside `Z` are replaced by `1`, the operators of the
atoms, records and pending records not booked inside `Z` (base, for a pending record) by `0`. -/
def zero (Z : Finset (Fin L)) (X : PX.State L) : PX.State L :=
  { X with
    gate := fun c => if X.part.cell c ⊆ Z then X.gate c else 1
    atom := fun j => if X.part.phys (X.atom j).book ⊆ Z then X.atom j else { X.atom j with op := 0 }
    ord := ⟨X.ord.idx, fun i => if X.part.phys (X.ord.entry i).book ⊆ Z then X.ord.entry i
      else { X.ord.entry i with op := 0 }⟩
    pend := ⟨X.pend.idx, fun q => if X.part.phys (X.pend.entry q).base ⊆ Z then X.pend.entry q
      else { X.pend.entry q with op := 0 }⟩ }

/-- **Every cell meeting `S` lies in `Z`.** For the guard of a register core (which lies in one cell,
`RegF.gcell`) this says: the cell of the core lies in `Z`. -/
def CellIn (Z : Finset (Fin L)) (X : PX.State L) (S : Finset (Fin L)) : Prop :=
  ∀ i ∈ S, X.part.cell (X.part.cellOf i) ⊆ Z

/-- **The gate table of the surrogate**: the gate `χ` is kept at the cores whose cell lies inside `Z`
(every cell meeting the guard lies in `Z`), and set to `0` at the others; `g` is kept everywhere.

DEVIATION from the plan (which keeps `χ` iff `clip L Pc.guard ⊆ Z`): the table of a core is booked on the
cell containing its guard, which may be larger than the guard (a stored cell grows when a later guard
absorbs it without absorbing the core). With the plan's `gtZ` such a core keeps its gate while the
surrogate zeroes its table, and `GapInv` of the surrogate fails. -/
def gtZ (Z : Finset (Fin L)) (X : PX.State L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ) :
    PP.Iv → ℝ × ℝ := fun I =>
  if ∃ Pc ∈ F.cores, Pc.iv = I ∧ CellIn Z X (clip L Pc.guard) then gt I else (0, (gt I).2)

/-! ## 3. The bundle -/

/-- **The zone bundle** carried along the completed local run (state `x`, zone `Z`): the zone invariant
of supports `QUSv.ZInv` and the six frame clauses in zone form. -/
structure ZC (Z : Finset (Fin L)) (x : WSt L) : Prop where
  s : QUSv.ZInv Z x.Y.st
  fa : FAZ Z x.Y.st
  dg : DiagZ Z x.Y.st
  j5 : J5Z Z x.Y.st
  tab : TabLocZ Z x.Y.st x.F
  gap : GapZ Z x.Y.st x.F x.gt
  fr : FrameZ Z x.Y.st x.F

/-- **The zone after the pass** (`QUSv.zonePass` with a one-site pad): the sites of `Z` within distance
`1` of the nominal support of no atom that leaves `Z`. -/
def zonePass1 (Z : Finset (Fin L)) (Y : GState L) : Finset (Fin L) :=
  Z.filter fun y => ∀ j, (∃ z ∈ I1RLDefs.aSupp Y j, Nat.dist z.val y.val ≤ 1) → I1RLDefs.aSupp Y j ⊆ Z

/-- **The cellular interior of `Z`**: the sites whose cell lies in `Z` (a union of cells, `⊆ Z`). -/
def cellInt (Z : Finset (Fin L)) (X : PX.State L) : Finset (Fin L) :=
  Z.filter fun y => X.part.cell (X.part.cellOf y) ⊆ Z

/-- **The register and global facts used by the F-lemmas** (the plan's `hreg`). None of them is an
operator clause in zone form: Hermiticity (`QUDRBirth.hermSt_wRunC`), (F-b) at the free sites
(`PX.DT.wRunC_FBf`), the register clauses (`RegDisj`, `RegOrd`, guards inside cells
`QUGCdReg2.gcell_runLD`, (K3)), and the bookkeeping of tables (`QUGSep.TabBook`, `I1TAdm.StoredOK`). -/
structure RegF (x : WSt L) : Prop where
  herm : I1WHerm.HermSt x.Y.st
  fbf : I1VFrame.FBf x.Y.st x.F
  disj : RegDisj x.F
  ord : PX.DT.RegOrd x.F
  gcell : ∀ Pc ∈ x.F.cores, (clip L Pc.iv).Nonempty → ∃ c, clip L Pc.guard ⊆ x.Y.st.part.cell c
  K3 : ∀ Pc ∈ x.F.cores, Pc.iv.Sub Pc.guard
  tabBook : QUGSep.TabBook x.Y.st x.F
  stored : I1TAdm.StoredOK x.Y.st x.F

end QUZ
