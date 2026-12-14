import imbrie.BirthGeometry
import imbrie.ext.Definitions

/-! # I1ZRoster · roster terms, families, and initial mask-only builders

Round `i1c`, worker Z1.

A **roster term** `RT` is the syntactic data `(deg, visit, flip)` of a prefix sector together with
its **syntactic weight** `wt : ℚ` (BT §3.3, RS 1.3.2 with `c_0 = c_1 = 1`):

* a letter (hard or soft) has weight `1`;
* a bracket `[a, x]` has weight `2 α_a α_x`, and a word of depth `m` with coefficient `κ` has weight
  `κ · 2^m α_seed ∏ α_{a_i}` (`rScale κ`).

`RFam`, `rTailFam`, `ROrig`, `rInitial`, `rPinit` mirror the prefix families and initial states
without values (reused by `I1YRoster`). Everything here is computable (no sample, no real number).

Proved here: `rInitial_congr`, `rPinit_congr` (the initial roster reads the mask only on `Λ`),
`rLeaves_wt` (every leaf has weight `1`). -/

set_option autoImplicit false

namespace I1ZRoster

open MBL ImbrieModel
open Birth.Geometry (Ival)

variable {L : ℕ}

/-! ## Roster terms -/

/-- The syntactic data of a prefix sector: degree, visit, flip. -/
structure Sk (L : ℕ) where
  deg : ℕ
  visit : Ival
  flip : Config L

/-- **A roster term**: the syntactic data of a prefix sector and its syntactic weight. -/
structure RT (L : ℕ) where
  deg : ℕ
  visit : Ival
  flip : Config L
  wt : ℚ

/-- The syntactic data of a roster term. -/
def RT.sk (x : RT L) : Sk L := ⟨x.deg, x.visit, x.flip⟩

/-- The leaf at site `i` (hard or soft letter): degree `1`, visit `{i}`, flip `X_i`, weight `1`. -/
def rLeaf (i : Fin L) : RT L := ⟨1, Ival.point i.val, Pi.single i 1, 1⟩

/-- The leaves of `Λ`, in site order (`Prefix.leaves`). -/
def rLeaves (L : ℕ) : List (RT L) := List.ofFn (rLeaf (L := L))

/-- `Prefix.Joins`, as a Boolean. -/
def rJoins (I J : Ival) : Bool := decide (I.lo ≤ J.hi + 1 ∧ J.lo ≤ I.hi + 1)

/-- A bracket `[a, x]`: degrees add, hull of the visits, flips add, weight `2 α_a α_x`. -/
def rBracket (g x : RT L) : RT L := ⟨g.deg + x.deg, g.visit.hull x.visit, g.flip + x.flip, 2 * g.wt * x.wt⟩

/-- A scalar `κ ≥ 0` on a sector multiplies its weight. -/
def rScale (c : ℚ) (x : RT L) : RT L := ⟨x.deg, x.visit, x.flip, c * x.wt⟩

/-- `Prefix.children`. -/
def rChildren (g : RT L) (xs : List (RT L)) : List (RT L) :=
  xs.flatMap fun x => if rJoins g.visit x.visit then [rBracket g x] else []

/-- `Prefix.layer`: all depth-`p` words. -/
def rLayer (gs xs : List (RT L)) : ℕ → List (RT L)
  | 0 => xs
  | p + 1 => gs.flatMap fun g => rChildren g (rLayer gs xs p)

/-- `Prefix.correction`: principal words `m/(m+1)!`, ordinary words `1/m!`, `m = k + 1`. -/
def rCorrection (gs off ordinary : List (RT L)) (k : ℕ) : List (RT L) :=
  (rLayer gs off (k + 1)).map (rScale ((k + 1 : ℚ) / ((k + 2).factorial : ℚ))) ++
    (rLayer gs ordinary (k + 1)).map (rScale ((k + 1).factorial : ℚ)⁻¹)

/-- `Prefix.finiteWords`. -/
def rFiniteWords (N : ℕ) (f : ℕ → List (RT L)) : List (RT L) := (List.range N).flatMap f

/-- `Prefix.Tail` without values. -/
inductive RTail (L : ℕ) where
  | zero
  | series (words : ℕ → List (RT L))
  | rotate (gs : List (RT L)) (old : RTail L)
  | add (left right : RTail L)

/-- `Prefix.wordTail`. -/
def rWordTail (N : ℕ) (gs off ordinary : List (RT L)) : RTail L :=
  .series fun k => rCorrection gs off ordinary (k + N)

/-- `Prefix.State` without values (no frame, no pending `Origin`s: the pending families are
`rPrun`'s). -/
structure RState (L : ℕ) where
  diagonal : List (RT L)
  regular : List (RT L)
  tail : RTail L

/-- `Prefix.select`. -/
def rSelect (j : ℕ) (x : RT L) : Bool := decide (x.deg = j)

/-- `Prefix.initial`: the hard leaves are regular. -/
def rInitial (mask : ℤ → Bool) (o : ℤ) (L : ℕ) : RState L :=
  ⟨[], (rLeaves L).filter (fun x => mask (o + x.visit.lo)), .zero⟩

/-! ## Families -/

/-- `SB.SFam` without values. -/
structure RFam (L : ℕ) where
  idx : Type
  term : idx → RT L

namespace RFam

def empty (L : ℕ) : RFam L := ⟨Empty, fun e => e.elim⟩

def ofList (xs : List (RT L)) : RFam L := ⟨Fin xs.length, xs.get⟩

def add (F G : RFam L) : RFam L := ⟨F.idx ⊕ G.idx, Sum.elim F.term G.term⟩

def series (w : ℕ → List (RT L)) : RFam L :=
  ⟨Σ k : ℕ, Fin (w k).length, fun x => (w x.1).get x.2⟩

/-- `SB.SFam.rotate`: the words of `layer gs [x] m`, coefficient `1/m!`. -/
def rotate (gs : List (RT L)) (F : RFam L) : RFam L :=
  ⟨Σ i : F.idx, Σ m : ℕ, Fin (rLayer gs [F.term i] m).length,
    fun x => rScale ((x.2.1.factorial : ℚ)⁻¹) ((rLayer gs [F.term x.1] x.2.1).get x.2.2)⟩

/-- `SB.SFam.integral`: the words of `layer gs [x] m`, coefficient `1/(m+1)!`. -/
def integral (gs : List (RT L)) (x : RT L) : RFam L :=
  ⟨Σ m : ℕ, Fin (rLayer gs [x] m).length,
    fun y => rScale (((y.1 + 1).factorial : ℚ)⁻¹) ((rLayer gs [x] y.1).get y.2)⟩

end RFam

/-- `SB.tailFam`. -/
def rTailFam : RTail L → RFam L
  | .zero => RFam.empty L
  | .series w => RFam.series w
  | .rotate gs t => (rTailFam t).rotate gs
  | .add t u => (rTailFam t).add (rTailFam u)

/-- `SB.POrig` without values: creation stage, origin record, family. -/
structure ROrig (L : ℕ) where
  born : ℕ
  seed : RT L
  fam : RFam L

/-- `SB.pinit`: the soft letters. -/
def rPinit (mask : ℤ → Bool) (o : ℤ) (L : ℕ) : List (ROrig L) :=
  ((rLeaves L).filter fun x => !mask (o + x.visit.lo)).map fun x => ⟨0, x, RFam.ofList [x]⟩

/-! ## The roster reads the mask on `Λ` only -/

theorem rLeaves_lo (x : RT L) (hx : x ∈ rLeaves L) : ∃ i : Fin L, x.visit.lo = (i.val : ℤ) := by
  unfold rLeaves at hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact ⟨i, rfl⟩

theorem rInitial_congr {mask mask' : ℤ → Bool} {o : ℤ}
    (h : ∀ i : Fin L, mask (o + i) = mask' (o + i)) : rInitial mask o L = rInitial mask' o L := by
  unfold rInitial
  congr 1
  apply List.filter_congr
  intro x hx
  obtain ⟨i, hi⟩ := rLeaves_lo x hx
  rw [hi]
  exact h i

theorem rPinit_congr {mask mask' : ℤ → Bool} {o : ℤ}
    (h : ∀ i : Fin L, mask (o + i) = mask' (o + i)) : rPinit mask o L = rPinit mask' o L := by
  unfold rPinit
  congr 1
  apply List.filter_congr
  intro x hx
  obtain ⟨i, hi⟩ := rLeaves_lo x hx
  rw [hi, h i]

theorem rLeaves_wt (x : RT L) (hx : x ∈ rLeaves L) : x.wt = 1 := by
  unfold rLeaves at hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  rfl

end I1ZRoster
