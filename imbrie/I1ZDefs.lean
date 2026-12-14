import imbrie.SBDefs
import imbrie.I1ZRoster
import imbrie.FHRun

/-! # I1ZDefs · roster index types, metadata builders, and `Roster` / `rosterView`

Round `i1c`, worker Z1. Sources: `formal_run.md` §2.3 (the roster and its metadata, Lemma R (i)),
§4 ((ZN)).

* `ordFamR`, `KeepZ`, `rlo`, `OrdIdxR`, `PosIdxR`, `PendIdxR`, `ordRT`, `posRT`, `pendRT`,
  `kindR`, `bookR`, `recR`, `precR`, `origR`: sample-free roster index types and metadata builders
  (reused by `I1YDefs`).
* `eraseρ`, `Roster`, `rosterView`, `rosterView_stripW`: the roster projection of a `GState`,
  forgetting operators, frame, gates, `nz`, and the register's waiting objects and cores. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1ZDefs

open MBL PX PX.PW PX.SB I1ZRoster

variable {L : ℕ}

/-- The regular records of degree `≥ a_0` of a roster state: the list and the words of the tail
(as `SB.ordFam`). -/
def ordFamR (s : RState L) : RFam L := (RFam.ofList s.regular).add (rTailFam s.tail)

/-- **The clause of `SB.Keep`/`SB.KeepP` that stays under (ZN)**: the left end of the visit (for a
pending record: of its origin record's visit) is a site of `Λ`. It reads the visit only. -/
abbrev KeepZ (x : RT L) : Prop := ∃ y : Fin L, (y.val : ℤ) = x.visit.lo

/-- The anchor: the site at the left end of the visit. -/
def rlo (x : RT L) (h : KeepZ x) : Fin L :=
  ⟨x.visit.lo.toNat, by obtain ⟨y, hy⟩ := h; omega⟩

theorem rlo_val (x : RT L) (h : KeepZ x) : ((rlo x h).val : ℤ) = x.visit.lo := by
  obtain ⟨y, hy⟩ := h
  simp only [rlo]
  omega

/-- Index of the ordinary ledger: every regular record of degree `≥ a_0` (list and tail). -/
abbrev OrdIdxR (s : RState L) : Type := {i : (ordFamR s).idx // KeepZ ((ordFamR s).term i)}

/-- Index of the positive atoms: every diagonal record of the prefix. -/
abbrev PosIdxR (s : RState L) : Type := {i : Fin s.diagonal.length // KeepZ (s.diagonal.get i)}

/-- Index of the pending stock: every member of every origin's family. -/
abbrev PendIdxR (os : List (ROrig L)) : Type :=
  Σ r : Fin os.length, {_i : (os.get r).fam.idx // KeepZ (os.get r).seed}

def ordRT (s : RState L) (i : OrdIdxR s) : RT L := (ordFamR s).term i.1
def posRT (s : RState L) (i : PosIdxR s) : RT L := s.diagonal.get i.1
def pendRT (os : List (ROrig L)) (q : PendIdxR os) : RT L := (os.get q.1).fam.term q.2.1

/-- The kinds of the atoms (bare terms; positive atoms with the syntactic weight). -/
def kindR (s : RState L) : (Fin L ⊕ Fin (L + 1)) ⊕ PosIdxR s → AtomKind L
  | .inl b => .bare b
  | .inr i => .pos (posRT s i).deg (rlo _ i.2) ((posRT s i).wt : ℝ) (buf (posRT s i).visit)

/-- The bookings of the atoms (as `SB.atom`). -/
def bookR (s : RState L) :
    (Fin L ⊕ Fin (L + 1)) ⊕ PosIdxR s → Finset (Fin (Partition.single L).n)
  | .inl b => (Partition.single L).meeting (bareSites b)
  | .inr i => buf (posRT s i).visit

/-- The ordinary record of a roster term with a given operator: grade = degree, anchor = left end
of the visit, **weight = the syntactic weight**, booking `I^{±1} ∩ Λ`. -/
def recR (F : Op L) (x : RT L) (h : KeepZ x) : Record L (Partition.single L).n :=
  ⟨F, x.deg, rlo x h, (x.wt : ℝ), buf x.visit⟩

/-- The pending record of a roster name with a given operator: anchor = left end of the origin
record's visit, `booking = base = I_q^{±1} ∩ Λ` (as `SB.pendEntry`). -/
def precR (os : List (ROrig L)) (F : Op L) (q : PendIdxR os) : PRecord L (Partition.single L).n :=
  ⟨⟨F, (pendRT os q).deg, rlo _ q.2.2, ((pendRT os q).wt : ℝ), buf (pendRT os q).visit⟩,
    buf (pendRT os q).visit⟩

/-- The origin of a roster origin: `I_o = I^{±1} ∩ Λ` of its record, `n_o` its degree; `nz` is
supplied by the sample. -/
def origR (os : List (ROrig L)) (r : Fin os.length) (nz : Bool) : Origin L :=
  ⟨buf (os.get r).seed.visit, (os.get r).seed.deg, nz⟩

/-! ## The roster of a state -/

/-- A table's raw budget is a sum of norms; the roster keeps the table and its core only. -/
def eraseρ : AtomKind L → AtomKind L
  | .bare b => .bare b
  | .pos p x α I0 => .pos p x α I0
  | .table K _ => .table K 0

/-- **The roster of a state** (`formal_run.md` §2.3): the names (index types) with their metadata —
clock, cells, atom kinds and bookings, grade/anchor/weight/booking of the ordinary records,
grade/anchor/weight/booking/extent of the pending records, the registers `N⁺`, `N^R`, the origins
with `I_o`, `n_o` and liveness, the origin map. No operator, no frame or gate, no flag `nz`, no
waiting object or core. -/
structure Roster (L : ℕ) where
  k : ℕ
  part : Partition L
  isPart : Fin part.n → Bool
  plus : Config L
  aIdx : Type
  akind : aIdx → AtomKind L
  abook : aIdx → Finset (Fin part.n)
  oIdx : Type
  ometa : oIdx → ℕ × Fin L × ℝ × Finset (Fin part.n)
  pIdx : Type
  pmeta : pIdx → ℕ × Fin L × ℝ × Finset (Fin part.n) × Finset (Fin part.n)
  Npos : Fin L → ℕ → ℝ
  Nres : Fin L → ℕ → ℝ
  gIdx : Type
  gmeta : gIdx → Finset (Fin L) × ℕ × Bool
  orig : pIdx → gIdx

/-- **The roster of a `GState`.** -/
def rosterView (Y : GState L) : Roster L where
  k := Y.st.k
  part := Y.st.part
  isPart := Y.st.isPart
  plus := Y.st.plus
  aIdx := Y.st.aIdx
  akind := fun j => eraseρ (Y.st.atom j).kind
  abook := fun j => (Y.st.atom j).book
  oIdx := Y.st.ord.idx
  ometa := fun i => ((Y.st.ord.entry i).grade, (Y.st.ord.entry i).anchor,
    (Y.st.ord.entry i).weight, (Y.st.ord.entry i).book)
  pIdx := Y.st.pend.idx
  pmeta := fun q => ((Y.st.pend.entry q).grade, (Y.st.pend.entry q).anchor,
    (Y.st.pend.entry q).weight, (Y.st.pend.entry q).book, (Y.st.pend.entry q).base)
  Npos := Y.st.Npos
  Nres := Y.st.Nres
  gIdx := Y.geo.oIdx
  gmeta := fun r => ((Y.geo.origin r).I, (Y.geo.origin r).n, Y.geo.live r)
  orig := Y.orig

/-- Stripping the register's waiting objects does not change the roster. -/
theorem rosterView_stripW (Y : GState L) : rosterView (PX.FH.stripW Y) = rosterView Y := rfl

end I1ZDefs
