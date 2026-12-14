import imbrie.PXState

/-! # PX · history clauses of a state (registers and raw atoms of tables)

`WellFormed` (Definition 2.2) bounds the registers `N⁺`, `N^R` (J10) and the table budgets (J8),
but nothing in it ties the registers to the atoms, or a table budget to the raw atoms it absorbed.
`Hist P ω o X` supplies exactly that, as a separate predicate (work order §5, second bullet):

* a **raw ledger**: a finite family of raw items (bare terms, positive atoms, pending records that
  were assigned to tables, transitively), each owned by a current table, with the data that 6.44
  reads (`RawKind`), located in its owner's cell;
* (J8′) every table budget is at most the sum of the bounds of the raw items it owns; raw bare
  items and current bare atoms have pairwise distinct sources;
* (J10′) per anchor and grade, the weight of the current positive atoms plus the raw positive
  items is at most `N⁺`; the weight of the raw residual items plus the pending stock is at most
  `N^R`;
* the promotion interval `I⁰` of a positive atom is an interval (needed by 6.33), and the pending
  stock is finite (so that its sums are finite sums).

Definitions only. Preservation (`init_hist`, `weak_hist`, `strong_hist`) is in
`PXHist.lean`; the consumers (6.33 `pos_meeting_le'`, 6.44 `hist_budget`) in `PXHistPos.lean`. -/

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace PX

open ImbrieModel

/-- A raw item absorbed by a table (Definition 2.3: "each raw atom is counted once ever"), with
only the data 6.44 reads. `void` is the image of a table (it carries nothing: its own raw items
are kept separately). -/
inductive RawKind (L : ℕ) where
  | bare (src : Fin L ⊕ Fin (L + 1))
  | pos (p : ℕ) (x : Fin L) (α : ℝ) (I0 : Finset (Fin L))
  | res (p : ℕ) (x : Fin L) (α : ℝ)
  | void

namespace RawKind
variable {L : ℕ}

/-- The norm bound of a raw item: the bare term's norm; `α Γ^p` for positive atoms and residuals
((J6) at assignment). -/
def bound (P : Params) (ω : Disorder) (o : ℤ) : RawKind L → ℝ
  | bare src => ‖bareTerm ω o src‖
  | pos p _ α _ => P.M α p
  | res p _ α => P.M α p
  | void => 0

/-- Weight at `(y, p)` of a raw positive item. -/
def posW (y : Fin L) (p : ℕ) : RawKind L → ℝ
  | pos p' x α _ => if x = y ∧ p' = p then α else 0
  | _ => 0

/-- Weight at `(y, p)` of a raw residual item. -/
def resW (y : Fin L) (p : ℕ) : RawKind L → ℝ
  | res p' x α => if x = y ∧ p' = p then α else 0
  | _ => 0

end RawKind

/-- The raw item an assigned atom becomes (a table becomes `void`: its raw items change owner). -/
def AtomKind.toRaw {L : ℕ} : AtomKind L → RawKind L
  | .bare src => .bare src
  | .pos p x α I0 => .pos p x α I0
  | .table _ _ => .void

/-- Weight at `(y, p)` of a current positive atom. -/
def AtomKind.posW {L : ℕ} (y : Fin L) (p : ℕ) (k : AtomKind L) : ℝ := k.toRaw.posW y p

/-- Weight at `(y, p)` of a pending record. -/
def PRecord.resW {L n : ℕ} (y : Fin L) (p : ℕ) (g : PRecord L n) : ℝ :=
  if g.anchor = y ∧ g.grade = p then g.weight else 0

/-- The raw ledger of a state: finitely many raw items, each owned by an atom (a table). -/
structure RawLedger {L : ℕ} (X : State L) where
  ι : Type
  fin : Fintype ι
  kind : ι → RawKind L
  owner : ι → X.aIdx

attribute [instance] RawLedger.fin

section Hist
variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

/-- The clauses of a raw ledger. Each clause is used by a named line (see `PXHist_notes.md`). -/
structure RawLedger.Good {X : State L} (R : RawLedger X) : Prop where
  /-- raw items are owned by tables (strong-step budget). -/
  ownerTable : ∀ r, (X.atom (R.owner r)).IsTable
  /-- (J8′) budget: `ρ_τ ≤ Σ` of the bounds of the raw items owned by `τ` (6.43–6.44). -/
  budget : ∀ j K ρ, (X.atom j).kind = .table K ρ →
    ρ ≤ ∑ r ∈ univ.filter (fun r => R.owner r = j), (R.kind r).bound P ω o
  /-- raw bare items: a site in the owner's cell (6.44: at most `3|c|` of them). -/
  bareLoc : ∀ r src, R.kind r = .bare src →
    (bareSites src ∩ X.part.phys (X.atom (R.owner r)).book).Nonempty
  /-- each bare term is counted once ever (6.44). -/
  bareInjR : ∀ r r' src, R.kind r = .bare src → R.kind r' = .bare src → r = r'
  bareInjA : ∀ j j' src, (X.atom j).kind = .bare src → (X.atom j').kind = .bare src → j = j'
  bareDisj : ∀ j r src, (X.atom j).kind = .bare src → R.kind r ≠ .bare src
  /-- raw positive items: the data of 6.33 frozen at assignment, `I⁰` meeting the owner's cell. -/
  posData : ∀ r p x α I0, R.kind r = .pos p x α I0 →
    1 ≤ p ∧ 0 ≤ α ∧ x ∈ I0 ∧ PKOutputs.IsInterval I0 ∧ (I0.card : ℝ) ≤ P.Cph * p ∧
      (I0 ∩ X.part.phys (X.atom (R.owner r)).book).Nonempty
  /-- raw residual items: anchor in the owner's cell (its base was inside the table's cell). -/
  resData : ∀ r p x α, R.kind r = .res p x α →
    1 ≤ p ∧ 0 ≤ α ∧ x ∈ X.part.phys (X.atom (R.owner r)).book
  /-- (J10′) positive weight: current positive atoms plus raw positive items, per `(y, p)`. -/
  posReg : ∀ y p, ∑ j, (X.atom j).kind.posW y p + ∑ r, (R.kind r).posW y p ≤ X.Npos y p
  /-- (J10′) residual weight: raw residual items plus the pending stock, per `(y, p)`. -/
  resReg : ∀ y p, ∑ r, (R.kind r).resW y p + ∑' q, (X.pend.entry q).resW y p ≤ X.Nres y p

/-- **History clauses of a state.** -/
structure Hist (X : State L) : Prop where
  pendFin : Finite X.pend.idx
  /-- the promotion interval of a positive atom is an interval (6.33). -/
  posIval : ∀ j p x α I0, (X.atom j).kind = .pos p x α I0 → PKOutputs.IsInterval I0
  raw : ∃ R : RawLedger X, R.Good P ω o

end Hist

end PX
