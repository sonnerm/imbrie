import imbrie.QLWin

/-! # QPBXWO · frozen signatures of the BX work order (package BXD, skeleton)

Round QA (2026-12-07/08), design package **BXD**; work order `BX_workorder.md`, design
`BX_design2.md`. This file freezes the definitions and the *statements* of the first packages of
the ladder from `QPBXMEx` (expressions of the run) to `QPBX.BXTheorem`. Statements are `Prop`s
(`…Stmt`) or `Prop`-structures (`…Facts`); the packages prove them. Nothing here is assumed or
used: no statement of this file is a hypothesis of any theorem.

* **MONO** `choices`: lexicographic choices from a finite family of lists.
* **BLK** `proj`, `labs`, `cmp`: compressions to local labels (`BX_design.md` §1).
* **CARRY** (S1): a carry commutes with the labels of every cell not touched by a new table.
* **KER**: the PV frame gap is a difference of the reference energies at spliced labels
  (rows = `actRow`), and the divided differences of `f_δ` obey product bounds, also at a zero row
  (risk 3, decision `BX_design2.md` §2). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW

namespace QPBXW

/-! ## MONO · monomials -/

/-- All choices of one element from each of `m` lists (in lexicographic order). -/
def choices {α : Type} : (m : ℕ) → (Fin m → List α) → List (Fin m → α)
  | 0, _ => [Fin.elim0]
  | m + 1, ls => (ls 0).flatMap fun a => (choices m fun k => ls k.succ).map fun f => Fin.cons a f

/-! ## BLK · compressions to local labels -/

section Blk
variable {L : ℕ}

/-- `u` carries the label `z` on `S`. -/
def Agree (S : Finset (Fin L)) (z u : Config L) : Prop := ∀ x ∈ S, u x = z x

/-- The projector `Π_{S,z}` onto the configurations equal to `z` on `S` (diagonal). -/
def proj (S : Finset (Fin L)) (z : Config L) : Op L :=
  Matrix.diagonal fun u => if Agree S z u then 1 else 0

/-- The labels on `S`: configurations vanishing off `S` (one per restriction to `S`). -/
def labs (S : Finset (Fin L)) : Finset (Config L) :=
  Finset.univ.filter fun z => ∀ x, x ∉ S → z x = 0

/-- The block `Π_{S,z} X Π_{S,z'}`. -/
def cmp (S : Finset (Fin L)) (z z' : Config L) (X : Op L) : Op L := proj S z * X * proj S z'

/-- The entrywise product with a real kernel. -/
def schurK (κ : Config L → Config L → ℝ) (X : Op L) : Op L :=
  Matrix.of fun u v => (κ u v : ℂ) * X u v

end Blk

/-! ## CARRY · S1 -/

/-- **CARRY** (mechanical): the step's `T` commutes with the labels on `S` when every new cell
meeting `S` has `T_{c′} = 1` (no table born there). -/
def CarryStmt : Prop :=
  ∀ (L : ℕ) (Z : GState L) (g : GData Z), IsStrong g.toStrongData →
    ∀ (S : Finset (Fin L)) (z : Config L),
      (∀ c', (g.part.cell c' ∩ S).Nonempty → g.T c' = 1) → Commute (g.Tall : Op L) (proj S z)

/-! ## KER · the shell kernel at local labels -/

/-- **KER-b** (mechanical): with every atom supported on its booking (`J2`), the gap of the PV
frame at the window `(l, r)` is the difference of the reference energies at the spliced labels
(`u` on the window, the plus label elsewhere): the kept rows of a shell are `actRow`-type values. -/
def GapRowStmt : Prop :=
  ∀ (L : ℕ) (X : State L) (B : Finset (Fin X.part.n)),
    (∀ j, MFI.SupportedOn (X.part.phys (X.atom j).book) (X.atom j).op) →
    ∀ (l r : ℕ) (u v : Config L),
      (X.pvFrame B).gap l r (Transfer.enc X.part u) (Transfer.enc X.part v) =
        Weak.eref X (MBL.splice (QLWin.winS X.part B l r) u X.plus) -
          Weak.eref X (MBL.splice (QLWin.winS X.part B l r) v X.plus)

/-- `max(|x|, δ)⁻¹`: the factor of one row. -/
def rowF (δ x : ℝ) : ℝ := (max |x| δ)⁻¹

/-- **KER-c** (mechanical, real analysis): the divided differences of the rule's `f_δ` obey the
product bounds of paper 16, and at a zero argument the factor moves onto the nonzero rows
(multiplicity), never onto `δ⁻¹` (risk 3, `BX_design2.md` §2). -/
structure DivDiffFacts (χ : Birth.Stage.Cutoff) : Prop where
  zero : ∀ δ x : ℝ, 0 < δ → |x| ≤ δ → PX.fW χ δ x = 0
  f_le : ∃ K : ℝ, ∀ δ x : ℝ, 0 < δ → |PX.fW χ δ x| ≤ K * rowF δ x
  first_le : ∃ K : ℝ, ∀ δ x y : ℝ, 0 < δ →
    |RecordStage.first (PX.fW χ δ) x y| ≤ K * rowF δ x * rowF δ y
  first_zero : ∃ K : ℝ, ∀ δ y : ℝ, 0 < δ →
    |RecordStage.first (PX.fW χ δ) 0 y| ≤ K * rowF δ y ^ 2
  second_symm : ∀ δ x y z : ℝ, 0 < δ →
    RecordStage.second (PX.fW χ δ) x y z = RecordStage.second (PX.fW χ δ) y x z ∧
      RecordStage.second (PX.fW χ δ) x y z = RecordStage.second (PX.fW χ δ) x z y
  second_le : ∃ K : ℝ, ∀ δ x y z : ℝ, 0 < δ →
    |RecordStage.second (PX.fW χ δ) x y z| ≤ K * rowF δ x * rowF δ y * rowF δ z
  second_zero : ∃ K : ℝ, ∀ δ y z : ℝ, 0 < δ →
    |RecordStage.second (PX.fW χ δ) 0 y z| ≤ K * rowF δ y * rowF δ z * (rowF δ y + rowF δ z)
  second_zero2 : ∃ K : ℝ, ∀ δ z : ℝ, 0 < δ →
    |RecordStage.second (PX.fW χ δ) 0 0 z| ≤ K * rowF δ z ^ 3

end QPBXW
