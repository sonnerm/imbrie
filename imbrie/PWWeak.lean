import imbrie.PWDefs
import imbrie.PXInvWeakB

/-! # PW · the weak pass with pending closure W10′ (`rule_spec.md` 1.4; BSO 2.2)

Built from the PX pass's pieces (`Weak.sel`, `Weak.short`, shells `Weak.Ahat`, `Weak.R`,
`Weak.base`, words `Weak.Word`, `Weak.newU`, promotions); only the split of the records between
the two ledgers changes:

* **ordinary** (`ordW'`): unselected records, and the words whose seed is ordinary (`W`, `g^d`,
  `g^off`; `OWord`). Entries are those of `Weak.ordW`.
* **pending** (`pendW'`): the old pending records **unchanged** (not conjugated: the change from
  `Weak.pendW`, decision D4), the residual `R_g` of **every** selected `g` (zero or not, D7.15;
  extent `B_g`), the words whose seed is `R_g` or a long `F_g` (`RWord`; extent = their booking
  `B_g ∪ ⋃ Σ_t`), and the words whose seed is an old pending record (`QWord`; extent
  `ext_q ∪ ⋃ Σ_t`, coefficient `1/m!`, the bracket rule `WeakB.RetK` from `ext_q`: a bracket with
  a shell disjoint from the extent is omitted).
* registers: `N⁺` as the PX pass; `N^R` gains the weights of **all** new pending records.
* register: one new origin per selected `g`, `I_o = I(B_g)`, `n_o = p_g`, `nz = (R_g ≠ 0)`; no
  waiting object (G1 belongs to the step, `rule_spec.md` 1.4 "Output").

`gpass`: the pass on `GState`. -/

noncomputable section
open scoped Classical
open Finset

namespace PX.PW

open MBL

variable {L : ℕ} (P : Params) (X : State L)

/-- Seed kinds whose words stay ordinary. -/
def OrdKind : Weak.SeedKind → Bool
  | .unsel => true
  | .diag => true
  | .off => true
  | .res => false
  | .long => false

/-- Words with an ordinary seed. -/
abbrev OWord := {w : Weak.Word P X // OrdKind w.2.1.1.1.2 = true}
/-- Words seeded by a residual `R_g` or a long `F_g`: pending, origin `o_g`. -/
abbrev RWord := {w : Weak.Word P X // ¬ OrdKind w.2.1.1.1.2 = true}

/-- **W10′** words seeded by an old pending record `q`: `m ≥ 1` accepted shells, each sharing a
cell with `ext_q` or an earlier shell. -/
abbrev QWord := Σ m : ℕ, {w : X.pend.idx × (Fin m → Weak.AccIx P X) //
  1 ≤ m ∧ WeakB.RetK (P := P) (X.pend.entry w.1).base w.2}

theorem rword_sel (w : RWord P X) : w.1.2.1.1.1.1 ∈ Weak.sel P X := by
  obtain ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hw⟩⟩, hk⟩ := w
  cases κ <;> simp [OrdKind] at hk <;> simp only [Weak.ValidSeed] at hv
  · exact (Finset.mem_filter.1 hv.2).1
  · exact (Finset.mem_filter.1 hv.2).1

namespace QWord
variable {P X}

def seed (w : QWord P X) : X.pend.idx := w.2.1.1
def shells (w : QWord P X) : Fin w.1 → Weak.AccIx P X := w.2.1.2

def op (w : QWord P X) : Op L :=
  (((1 : ℝ) / w.1.factorial : ℝ) : ℂ) • Weak.nest P X (X.pend.entry w.seed).op w.shells
def grade (w : QWord P X) : ℕ :=
  (X.pend.entry w.seed).grade + ∑ i, Weak.tGrade P X (w.shells i).1.1 (w.shells i).1.2
def weight (w : QWord P X) : ℝ :=
  (2 ^ w.1 / w.1.factorial : ℝ) * (X.pend.entry w.seed).weight *
    ∏ i, Weak.tWeight P X (w.shells i).1.1 (w.shells i).1.2
def shellBook (w : QWord P X) : Finset (Fin X.part.n) :=
  univ.biUnion fun i => Weak.tBook X (w.shells i).1.1 (w.shells i).1.2

/-- The extent of a `q`-word: `ext_q ∪ ⋃ Σ_t`. -/
def ext (w : QWord P X) : Finset (Fin X.part.n) := (X.pend.entry w.seed).base ∪ w.shellBook

/-- The pending record of a `q`-word, booked on its extent (as an `R`-word is booked on its
booking `B_g ∪ ⋃ Σ_t`). Booking it on `Σ_q ∪ ⋃ Σ_t` would not do: the shells are retained
against `ext_q`, so that union need not be consecutive and `(J2).pend` would fail. -/
def rec (w : QWord P X) : PRecord L X.part.n :=
  ⟨⟨w.op, w.grade, (X.pend.entry w.seed).anchor, w.weight, w.ext⟩, w.ext⟩

end QWord

/-- The origin record `R_g` of a selected `g` (zero or not): extent `B_g`. -/
def rRec (i : {i // i ∈ Weak.sel P X}) : PRecord L X.part.n :=
  ⟨⟨Weak.R P X i.1, (X.ord.entry i.1).grade, (X.ord.entry i.1).anchor, Weak.Rweight P X i.1,
    (X.ord.entry i.1).book⟩, Weak.base X i.1⟩

/-- The pending record of an `R`-word: the PX word record, extent = its booking. -/
def rwRec (w : RWord P X) : PRecord L X.part.n :=
  ⟨(Weak.ordW P X).entry (.inr w.1), Weak.wBook P X w.1⟩

/-- New pending records of the pass. -/
abbrev NewIdx := {i // i ∈ Weak.sel P X} ⊕ RWord P X ⊕ QWord P X

def newEntry : NewIdx P X → PRecord L X.part.n
  | .inl i => rRec P X i
  | .inr (.inl w) => rwRec P X w
  | .inr (.inr w) => w.rec

/-- **W10′, the new pending stock.** Old pending records unchanged, then the new ones. -/
def pendW' : PLedger L X.part.n where
  idx := X.pend.idx ⊕ NewIdx P X
  entry
    | .inl q => X.pend.entry q
    | .inr n => newEntry P X n

/-- The new ordinary ledger: unselected records and ordinary-seeded words. -/
def ordW' : Ledger L X.part.n where
  idx := {i // i ∉ Weak.sel P X} ⊕ OWord P X
  entry
    | .inl i => X.ord.entry i.1
    | .inr w => (Weak.ordW P X).entry (.inr w.1)

/-- **The intermediate state of W10′.** As `Weak.interState` except the two ledgers and `N^R`. -/
def wstate : State L where
  k := X.k
  part := X.part
  isPart := X.isPart
  gate := X.gate
  U := Weak.newU P X
  plus := X.plus
  aIdx := X.aIdx ⊕ {i // i ∈ Weak.short P X}
  aFin := inferInstance
  atom
    | .inl j => X.atom j
    | .inr i => Weak.promote X i.1
  ord := ordW' P X
  pend := pendW' P X
  Npos := (Weak.interState P X).Npos
  Nres := fun y p => X.Nres y p + ∑' n : NewIdx P X, (newEntry P X n).resW y p

theorem wstate_atom : (wstate P X).atom = (Weak.interState P X).atom := by
  funext j; rcases j with j | j <;> rfl

theorem wstate_D : (wstate P X).D = (Weak.interState P X).D := by
  unfold State.D; rw [wstate_atom]; rfl

/-! ## The pass on `GState` -/

/-- The register after the pass: one new origin per selected record (D7.15); nothing else. -/
def passGeo (Y : GState L) : Geo L :=
  { Y.geo with
    oIdx := Y.geo.oIdx ⊕ {i // i ∈ Weak.sel P Y.st}
    origin := fun
      | .inl o => Y.geo.origin o
      | .inr i => ⟨Y.st.part.phys (Weak.base Y.st i.1), (Y.st.ord.entry i.1).grade,
          decide (Weak.R P Y.st i.1 ≠ 0)⟩
    live := fun
      | .inl o => Y.geo.live o
      | .inr _ => true }

/-- Origins of the records of the pass: old records keep theirs, `R_g` and its words get `o_g`,
`q`-words get the origin of `q`. -/
def passOrig (Y : GState L) : (pendW' P Y.st).idx → (passGeo P Y).oIdx
  | .inl q => .inl (Y.orig q)
  | .inr (.inl i) => .inr i
  | .inr (.inr (.inl w)) => .inr ⟨_, rword_sel P Y.st w⟩
  | .inr (.inr (.inr w)) => .inl (Y.orig w.seed)

/-- **The weak pass on `(X, 𝔊)`** (`rule_spec.md` 1.4). -/
def gpass (Y : GState L) : GState L where
  st := wstate P Y.st
  geo := passGeo P Y
  orig := passOrig P Y

end PX.PW
