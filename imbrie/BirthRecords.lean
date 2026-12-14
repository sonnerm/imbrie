import imbrie.BirthGeometry
import imbrie.ActiveSpanContraction
import imbrie.Model

/-!
# The recursion with births: records

Definitions only; see `birth_recursion_design.md` (R1–R3 refer to that note). This file
transcribes Definition `fixspec:state` (the record tuple, lines 1016–1029), the structural
constructors (lines 1044–1078), Definition `fixinv:records` and the constructor table
`fixinv:table` (lines 4410–4527), and the origin roster of `fixspec:origin-transfer` (lines
1220–1232).

* `Phase`, `Clock`: the execution clock with its lexicographic order.
* `Support`: declared interval, raw quantum ports, raw ordinary controls, ordinary flip set.
* `Record L`: a frozen expression `Disorder → Op L` with its syntactic metadata. All
  metadata are independent of the disorder: a zero value erases nothing.
* `Record.diagPart`, `.offPart`, `.shell`, `.residual`, `.comm`, `.release`, `.promote`:
  the constructor table. `Record.M`, `Record.S`: the two majorants.
* `Family L`: an indexed family of records with its sum.
* `Origin L`, `Pending L`: the pending-origin roster.
* `Contact`, `ActiveIncidence`, `CoveredOutside`: interfaces for the probability trees.
-/

noncomputable section
open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Birth.Records

open ImbrieModel.Birth.Geometry

/-! ## The clock -/

/-- The eight phases of a regular stage (Definition `fixspec:phases`, lines 1117–1157). -/
inductive Phase
  | freeze
  | select
  | shells
  | origins
  | bch
  | promote
  | seed
  | commit
  deriving DecidableEq

def Phase.idx : Phase → Fin 8
  | .freeze => 0
  | .select => 1
  | .shells => 2
  | .origins => 3
  | .bch => 4
  | .promote => 5
  | .seed => 6
  | .commit => 7

theorem Phase.idx_injective : Function.Injective Phase.idx := by
  intro a b
  cases a <;> cases b <;> decide

/-- The execution clock: stage, phase, and an internal subphase number (lines 1158–1161).
Prefix elimination step `j` has stage `⊥` and subphase `j`. -/
structure Clock where
  stage : Stage
  phase : Phase
  sub : ℕ

def Clock.key (t : Clock) : Stage ×ₗ Fin 8 ×ₗ ℕ := toLex (t.stage, toLex (t.phase.idx, t.sub))

theorem Clock.key_injective : Function.Injective Clock.key := by
  rintro ⟨s, p, n⟩ ⟨s', p', n'⟩ h
  have h1 := congrArg (fun x => (ofLex x).1) h
  have h2 := congrArg (fun x => (ofLex (ofLex x).2).1) h
  have h3 := congrArg (fun x => (ofLex (ofLex x).2).2) h
  simp only [Clock.key, ofLex_toLex] at h1 h2 h3
  obtain rfl := h1
  obtain rfl := Phase.idx_injective h2
  obtain rfl := h3
  rfl

/-- The lexicographic order on (stage, phase, subphase). -/
instance : LinearOrder Clock := LinearOrder.lift' Clock.key Clock.key_injective

theorem Clock.lt_iff {t t' : Clock} : t < t' ↔ t.key < t'.key := Iff.rfl

/-- The prefix precedes every regular stage, and selection precedes commitment. -/
theorem Clock.example_order :
    (⟨⊥, .commit, 7⟩ : Clock) < ⟨((0 : ℕ) : Stage), .freeze, 0⟩ ∧
      (⟨((3 : ℕ) : Stage), .select, 0⟩ : Clock) < ⟨((3 : ℕ) : Stage), .commit, 0⟩ := by
  constructor
  · rw [Clock.lt_iff]
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (WithBot.bot_lt_coe 0))
  · rw [Clock.lt_iff]
    refine Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, ?_⟩)
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by decide))

/-! ## Declared support -/

/-- The declared support of a record: the immutable physical interval `J_g` containing
every port; the raw quantum ports (`spins`); the raw ordinary `Z` controls; and the
conservative ordinary flip set `A_ord(g)`. The raw port list `𝒫_g` is `ports`. -/
structure Support where
  ival : Ival
  spins : Finset ℤ
  controls : Finset ℤ
  flips : Finset ℤ

namespace Support

/-- The raw port list: every spin and control port. -/
def ports (σ : Support) : Finset ℤ := σ.spins ∪ σ.controls

/-- Every port lies in the declared interval, and flips are quantum ports. -/
def WellFormed (σ : Support) : Prop := (∀ x ∈ σ.ports, σ.ival.Mem x) ∧ σ.flips ⊆ σ.spins

/-- The whole declared support (interval, spins, controls) lies in `B`. -/
def Within (σ : Support) (B : Ival) : Prop := σ.ival ≤ B ∧ ∀ x ∈ σ.ports, B.Mem x

/-- Some raw quantum port or raw ordinary control lies in `B`. -/
def Touches (σ : Support) (B : Ival) : Prop := ∃ x ∈ σ.ports, B.Mem x

/-- Support of a product or commutator: hull of the intervals, union of ports and flips
(lines 1046–1048). -/
def join (σ τ : Support) : Support :=
  ⟨σ.ival.hull τ.ival, σ.spins ∪ τ.spins, σ.controls ∪ τ.controls, σ.flips ∪ τ.flips⟩

/-- A support with interval `I` and no port. -/
def bare (I : Ival) : Support := ⟨I, ∅, ∅, ∅⟩

end Support

/-! ## Parameter boxes -/

/-- The left end and span of the coordinate-block interval of a box of sites: the blocks
`lo - 1, …, hi`, the first of which carries the left boundary bond (reading R1). -/
def blockLo (Q : Ival) : ℤ := Q.lo - 1

def blockSpan (Q : Ival) : ℕ := Q.span + 1

/-- The coordinate radius `r_Q`: the Euclidean norm of the coordinates
`{h_i, Γ_i : i ∈ Q} ∪ {J_{lo-1}, …, J_{hi}}` (line 2909). -/
def radius (Q : Ival) (ω : Disorder) : ℝ :=
  Real.sqrt (∑ x ∈ Q.sites, (field ω x ^ 2 + transverse ω x ^ 2) +
    ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω k ^ 2)

/-- Two samples agree on the coordinates of the box. -/
def AgreeOn (Q : Ival) (ω ω' : Disorder) : Prop :=
  (∀ x, Q.Mem x → field ω x = field ω' x ∧ transverse ω x = transverse ω' x) ∧
    ∀ k, Q.lo - 1 ≤ k → k ≤ Q.hi → bond ω k = bond ω' k

/-! ## Records -/

inductive Status
  /-- an atom of the commuting reference -/
  | atom
  /-- a regular circuit -/
  | regular
  /-- a pending (red) origin: the unchanged carry of an aggregate residual -/
  | origin
  /-- a pending descendant of an origin -/
  | descendant
  deriving DecidableEq

/-- A record: the frozen formal expression together with its immutable syntactic data
(lines 1016–1029, 4410–4426). `expr` is a function of the disorder for the fixed formal
history; everything else is independent of the disorder. -/
structure Record (L : ℕ) where
  /-- the expression `F_g`; the operator at the sample `ω` is `expr ω` -/
  expr : Disorder → Op L
  status : Status
  /-- paid degree `p_g` -/
  paid : ℕ
  /-- bare inventory weight `w_g` -/
  bare : ℕ
  /-- positive combinatorial weight `α_g` -/
  weight : ℝ
  supp : Support
  /-- complete original-coordinate box `Q_g`, as an interval of sites -/
  box : Ival
  /-- creation stage and phase `t_g` -/
  clock : Clock
  /-- deterministic anchor `i_g` -/
  anchor : ℤ
  /-- ancestry: creation clock and immutable base of its pending origin, if any (R3) -/
  origin : Option (Clock × Ival)
  /-- the seed interval inserted for this origin, if it has a waiting owner (R2) -/
  owner : Option Ival
  /-- created by a crowded reset: the strong majorant `S_g` applies -/
  crowded : Bool

namespace Record

variable {L : ℕ}

/-- The operator at a sample. -/
def op (r : Record L) (ω : Disorder) : Op L := r.expr ω

/-- The expression reads only the coordinates of its box. -/
def DependsOnBox (r : Record L) : Prop := ∀ ω ω', AgreeOn r.box ω ω' → r.expr ω = r.expr ω'

/-- A raw quantum port or raw ordinary `Z` control in `B` (line 1204). -/
def Touches (r : Record L) (B : Ival) : Prop := r.supp.Touches B

/-- The structural conditions of Definition `fixinv:records`: `1 ≤ p ≤ w`, `α > 0`, the
anchor in the declared interval, ports in the declared interval. -/
structure WellFormed (r : Record L) : Prop where
  paid_pos : 1 ≤ r.paid
  paid_le : r.paid ≤ r.bare
  weight_pos : 0 < r.weight
  anchor_mem : r.supp.ival.Mem r.anchor
  supp_wf : r.supp.WellFormed

/-- The weak majorant `M_g = α_g δ_aux^(w_g - p_g) Γ^(p_g)` (line 4429). -/
def M (δaux Γ : ℝ) (r : Record L) : ℝ := r.weight * δaux ^ (r.bare - r.paid) * Γ ^ r.paid

/-- The strong majorant `S_g = α_g δ_aux^(w_g - p_g) γ^(p_g)`, for crowded generators. -/
def S (δaux γ : ℝ) (r : Record L) : ℝ := r.weight * δaux ^ (r.bare - r.paid) * γ ^ r.paid

/-- The zero record at site `0`, grade and bare weight one. -/
def zero (L : ℕ) : Record L where
  expr := fun _ => 0
  status := .regular
  paid := 1
  bare := 1
  weight := 1
  supp := ⟨Ival.point 0, {0}, ∅, {0}⟩
  box := Ival.point 0
  clock := ⟨⊥, .freeze, 0⟩
  anchor := 0
  origin := none
  owner := none
  crowded := false

theorem zero_wellFormed (L : ℕ) : (zero L).WellFormed where
  paid_pos := le_refl _
  paid_le := le_refl _
  weight_pos := one_pos
  anchor_mem := by simp [zero, Ival.Mem, Ival.point, Ival.hi]
  supp_wf := by
    simp [zero, Support.WellFormed, Support.ports, Ival.Mem, Ival.point, Ival.hi]

theorem zero_dependsOnBox (L : ℕ) : (zero L).DependsOnBox := fun _ _ _ => rfl

/-! ### The constructor table (Definition `fixinv:table`) -/

/-- Paid degree, bare weight and numerical weight of an optional connector. The empty
connector has `w = p = 0` and `α = 1` (line 4489). -/
def optPaid (c : Option (Record L)) : ℕ := c.elim 0 Record.paid

def optBare (c : Option (Record L)) : ℕ := c.elim 0 Record.bare

def optWeight (c : Option (Record L)) : ℝ := c.elim 1 Record.weight

def optJoin (σ : Support) (c : Option (Record L)) : Support := c.elim σ fun r => σ.join r.supp

def optHull (Q : Ival) (c : Option (Record L)) : Ival := c.elim Q fun r => Q.hull r.box

/-- The diagonal piece `D = 𝒯(W)` of a selected split: same `w, p, α`, no ordinary flip, a
new record created once (lines 3174, 4495–4497). -/
def diagPart (W : Record L) (T : Disorder → Op L → Op L) (box : Ival) (t : Clock) : Record L :=
  { W with
    expr := fun ω => T ω (W.expr ω)
    supp := { W.supp with flips := ∅ }
    box := box
    clock := t
    crowded := false }

/-- The off-diagonal piece `O = W - 𝒯(W)`: `α_O = 2 α_W`, same `w, p`, same flip set. -/
def offPart (W : Record L) (T : Disorder → Op L → Op L) (box : Ival) (t : Clock) : Record L :=
  { W with
    expr := fun ω => W.expr ω - T ω (W.expr ω)
    weight := 2 * W.weight
    box := box
    clock := t
    crowded := false }

/-- An inverse shell with principal `O` and at most two connectors (lines 1049–1057,
4498–4505). `principalPaid` is the principal's grade `n`, or the reset grade `P` when
crowded; connector degrees and all bare weights are unchanged. -/
def shell (O : Record L) (c₁ c₂ : Option (Record L)) (principalPaid : ℕ) (crowded : Bool)
    (Ksh : ℝ) (box : Ival) (t : Clock) (f : Disorder → Op L) : Record L where
  expr := f
  status := .regular
  paid := principalPaid + optPaid c₁ + optPaid c₂
  bare := O.bare + optBare c₁ + optBare c₂
  weight := Ksh * O.weight * optWeight c₁ * optWeight c₂
  supp := optJoin (optJoin O.supp c₁) c₂
  box := optHull (optHull box c₁) c₂
  clock := t
  anchor := O.anchor
  origin := none
  owner := none
  crowded := crowded

/-- The aggregate residual `R_O = O + [A_O, E]` of a principal: a new pending origin with
the principal's original grade and bare weight, `α = C_res (1 + n)^5 α_O`, and one raw
interval `base` containing all its shell and commutator ports (lines 1057–1061,
4510–4514). -/
def residual (O : Record L) (Cres : ℝ) (base : Ival) (ports : Support) (box : Ival)
    (t : Clock) (owner : Option Ival) (f : Disorder → Op L) : Record L where
  expr := f
  status := .origin
  paid := O.paid
  bare := O.bare
  weight := Cres * (1 + (O.paid : ℝ)) ^ 5 * O.weight
  supp := { ports with ival := base }
  box := box
  clock := t
  anchor := O.anchor
  origin := some (t, base)
  owner := owner
  crowded := false

/-- One BCH prefix `F_j = coef · [A, F_{j-1}]`: additive paid and bare degrees,
`α = wfac · α_A α_F` (with `wfac = 2/j`, or `2/(j+1)` for a new origin), union of ports,
hulls of the intervals and boxes (lines 1046–1048, 4515–4519). The status, anchor, ancestry
and owner are those of the seed. -/
def comm (A F : Record L) (coef wfac : ℝ) (t : Clock) : Record L where
  expr := fun ω => (coef : ℂ) • (A.expr ω * F.expr ω - F.expr ω * A.expr ω)
  status := F.status
  paid := A.paid + F.paid
  bare := A.bare + F.bare
  weight := wfac * A.weight * F.weight
  supp := F.supp.join A.supp
  box := F.box.hull A.box
  clock := t
  anchor := F.anchor
  origin := F.origin
  owner := F.owner
  crowded := false

/-- Release of a pending descendant into the regular family: a transfer, the same record
with its expression, degrees, weight, clock, ports, box and ancestry (lines 1250–1254). -/
def release (r : Record L) : Record L := { r with status := .regular }

/-- Promotion of a selected diagonal piece into the reference: the same record. -/
def promote (r : Record L) : Record L := { r with status := .atom }

/-- A descendant created by transport of a pending record. -/
def asDescendant (r : Record L) : Record L := { r with status := .descendant }

theorem release_paid (r : Record L) : r.release.paid = r.paid := rfl
theorem release_expr (r : Record L) : r.release.expr = r.expr := rfl
theorem release_supp (r : Record L) : r.release.supp = r.supp := rfl
theorem release_box (r : Record L) : r.release.box = r.box := rfl
theorem release_clock (r : Record L) : r.release.clock = r.clock := rfl

end Record

/-! ## Families -/

/-- An indexed family of records. Distinct indices are distinct records, whatever their
data. -/
structure Family (L : ℕ) where
  ι : Type
  get : ι → Record L

namespace Family

variable {L : ℕ}

def empty (L : ℕ) : Family L := ⟨Empty, Empty.elim⟩

/-- The terms of the family at a sample. -/
def terms (F : Family L) (ω : Disorder) : F.ι → Op L := fun i => (F.get i).expr ω

def Summable (F : Family L) (ω : Disorder) : Prop := _root_.Summable (F.terms ω)

/-- The sum of the family at a sample (zero when not summable). -/
def total (F : Family L) (ω : Disorder) : Op L := ∑' i, F.terms ω i

def filter (F : Family L) (p : F.ι → Prop) : Family L := ⟨{i // p i}, fun i => F.get i⟩

def append (F G : Family L) : Family L := ⟨F.ι ⊕ G.ι, Sum.elim F.get G.get⟩

def map (F : Family L) (f : Record L → Record L) : Family L := ⟨F.ι, fun i => f (F.get i)⟩

def ofFn {n : ℕ} (f : Fin n → Record L) : Family L := ⟨Fin n, f⟩

/-- The disjoint union of a family of families. -/
def sigma {κ : Type} (F : κ → Family L) : Family L := ⟨Σ k, (F k).ι, fun x => (F x.1).get x.2⟩

def Mem (F : Family L) (r : Record L) : Prop := ∃ i, F.get i = r

theorem summable_empty (ω : Disorder) : (empty L).Summable ω := by
  have : IsEmpty (empty L).ι := inferInstanceAs (IsEmpty Empty)
  exact _root_.summable_empty

theorem total_empty (ω : Disorder) : (empty L).total ω = 0 := by
  have : IsEmpty (empty L).ι := inferInstanceAs (IsEmpty Empty)
  exact tsum_empty

end Family

/-! ## The pending-origin roster -/

/-- A pending origin (lines 1224–1226): its original record, whose declared interval is the
immutable nonempty spin base `I_o`; its unretired/retired status; and all its currently
pending descendants, the unchanged carry among them. A zero value changes none of these. -/
structure Origin (L : ℕ) where
  orig : Record L
  retired : Bool
  desc : Family L

/-- The immutable base `I_o`. -/
def Origin.base {L : ℕ} (o : Origin L) : Ival := o.orig.supp.ival

/-- The roster of pending origins. Membership is distinct from the presence of a waiting
seed (line 1223). -/
structure Pending (L : ℕ) where
  ι : Type
  origin : ι → Origin L

namespace Pending

variable {L : ℕ}

def empty (L : ℕ) : Pending L := ⟨Empty, Empty.elim⟩

/-- All pending records. -/
def family (P : Pending L) : Family L := Family.sigma fun i => (P.origin i).desc

def total (P : Pending L) (ω : Disorder) : Op L := P.family.total ω

theorem isEmpty_empty : IsEmpty (empty L).family.ι :=
  ⟨fun x => Empty.elim (Sigma.fst (β := fun k : Empty => ((Empty.elim k : Origin L).desc).ι) x)⟩

theorem summable_empty (ω : Disorder) : (empty L).family.Summable ω := by
  have := isEmpty_empty (L := L)
  exact _root_.summable_empty

theorem total_empty (ω : Disorder) : (empty L).total ω = 0 := by
  have := isEmpty_empty (L := L)
  exact tsum_empty

end Pending

/-! ## Interfaces for the probability trees -/

/-- Contact of two records is recorded on the full declared footprint, spectators and
controls included (checklist item 3; the retention rule of lines 1067–1073). -/
def Contact {L : ℕ} (r r' : Record L) : Prop := r.supp.ival.Meets r'.supp.ival

/-- An active incidence: an actual nonzero commutator at the sample, before absolute values
or label summation (lines 1039–1040). -/
def ActiveIncidence {L : ℕ} (r r' : Record L) (ω : Disorder) : Prop :=
  r.expr ω * r'.expr ω - r'.expr ω * r.expr ω ≠ 0

/-- A commutator of records without contact is omitted as identically zero; this is the
statement that the omission is sound. It is a property to be proved of the records of a
run, not a definition of the run. -/
def ContactSound {L : ℕ} (r r' : Record L) : Prop :=
  ¬ Contact r r' → ∀ ω, ¬ ActiveIncidence r r' ω

/-- Coverage of the cell `c` of the node `v` by a cut outside the subtree of `v`: a leaf
that is not below `v` contains `c` (checklist item 1). -/
def CoveredOutside {n : ℕ} (T : ActiveSpan.Tree n) (v : List ℕ) (c : Fin n) : Prop :=
  ∃ ℓ ∈ T.leaves, ¬ v <+: ℓ ∧ c ∈ T.I ℓ

/-- Every cell of the node is covered from outside its subtree. -/
def OutsideCovered {n : ℕ} (T : ActiveSpan.Tree n) (v : List ℕ) : Prop :=
  ∀ c ∈ T.cells v, CoveredOutside T v c

/-- In the example tree, cell `2` of the node `[1]` is covered from outside by the leaf
`[0]`; cell `4` is covered only from inside. -/
theorem coveredOutside_example :
    CoveredOutside ActiveSpan.W [1] 2 ∧ ¬ CoveredOutside ActiveSpan.W [1] 4 := by
  unfold CoveredOutside
  decide

end ImbrieModel.Birth.Records
