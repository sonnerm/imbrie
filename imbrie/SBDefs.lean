import imbrie.RSDefs

/-! # SB · the prefix as the start of the rule's run: the start state (definitions)

Design round `SB_workorder.md`, `SB_log.md`. After F1 (`Params.Valid.one_le_a0`) the rule's run
at legal parameters starts at **PX clock 1** (`P.a 0 = a_pre`, `P.a 1 = a_0`) from the output of
the prefix (`rule_spec.md` 1.3, D7.18). This file defines **the map from the prefix to that start
state**: a `GState` at clock 1 and a register `R`, built from `ImbrieModel.Prefix.run` (the
prefix of `Prefix.lean`, which is the rule's prefix: unit stages `j = 1, …, a_0 − 1`, inverse
`f_δ(ad E_0)` with `δ = r_{Q(I)} ε^{κ_pre}`, principal / ordinary / integral coefficients,
soft letters pending, residuals `(1 − χ)c` pending; `SB_log.md` §2.1).

What `Prefix.run` does not give, and what is defined here (`SB_log.md` §2.2):

* `Prefix.run` stores the regular records of degree `≥ a_0` as a finite list plus a `Tail` (nested
  rotations of word series), and each pending origin as one operator `current` (the sum of all its
  transported descendants). A PX `State` needs **individual records** (grade, anchor, weight,
  booking). `SFam` is a family of sectors; `tailFam` expands a `Tail` word by word (a rotation
  `exp(ad A)` of a seed `x` gives the words of `layer gs [x] m`, scaled by `1/m!`), and `prun`
  runs the pending origins as families beside `Prefix.run` (`pstep` mirrors `Prefix.advance`:
  old origins rotated, new residuals with the integral series `1/(m+1)!`).
* **Weights** are norm-tight, `α = ‖F‖ / Γ^p` (`tw`), and records with `F = 0` are not entered
  (zero sectors of the pinching, zero words). The paper's syntactic weights (BT §3.3) are not
  computable from `Prefix.run` (a word of `layer` does not record which generators it carries);
  with tight weights (J6) is an identity and (J10) is an inventory of norms, which `Prefix`'s
  through-site inventory controls under an `ε`-smallness (`SB_log.md` §4).
* **Anchors**: the left end of the visit for ordinary records and positive atoms; the left end of
  the visit of the origin record for pending records (so that `anchor ∈ I_o`, (P2)).
* **Bookings**: cells are sites (`Partition.single`); a record with visit `I` is booked on the
  sites of `I^{±1} ∩ Λ` (`buf`), the declared support of BT §3.2 / `rule_spec.md` 1.3.2;
  pending records have `booking = base = ext = I_q^{±1} ∩ Λ`.
* **Origins**: one per prefix origin (soft letter or residual of a selected record), with
  `I_o = I^{±1} ∩ Λ` of the origin record, `n_o` its degree, `nz` = the origin record is nonzero.
* **The register**: the step of PX clock 0 on the empty register with the prefix seeds
  `(I_o, n_o, nz)` (`PP.strongRegLog (cfg par 0)`): G1 with requirement `b = par.a 1 = a_0`, G2
  (stable coalescence), and nothing is eligible (`RS.first_clock`). This is `rule_spec.md` 1.3
  (iv) "seed insertion and stable coalescence once, at the end, with requirement `a_0`".

Nothing here is proved about the objects; the statements are in `SBStart.lean`. -/

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace PX.SB

open MBL ImbrieModel PX.PW PX.RS
open Birth.Geometry (Ival)
open Birth.Stage (Numerics Cutoff)

/-! ## Families of sectors -/

/-- A family of prefix sectors (regular terms), on an arbitrary index type. -/
structure SFam (L : ℕ) where
  idx : Type
  term : idx → Prefix.Regular L

namespace SFam
variable {L : ℕ}

def empty (L : ℕ) : SFam L := ⟨Empty, fun e => e.elim⟩

/-- The entries of a list, with multiplicity. -/
def ofList (xs : List (Prefix.Regular L)) : SFam L := ⟨Fin xs.length, xs.get⟩

def add (F G : SFam L) : SFam L := ⟨F.idx ⊕ G.idx, Sum.elim F.term G.term⟩

/-- The words of a `Tail.series` node: depth index `k`, position in `words k`. -/
def series (w : ℕ → List (Prefix.Regular L)) : SFam L :=
  ⟨Σ k : ℕ, Fin (w k).length, fun x => (w x.1).get x.2⟩

/-- **Full conjugation by `exp(Σ gs)`, word by word**: a seed `x` becomes the words of
`layer gs [x] m` scaled by `1/m!`, `m ≥ 0` (`Prefix.full_words`: they sum to `e^A x e^{-A}`). -/
def rotate (gs : List (Prefix.Generator L)) (F : SFam L) : SFam L :=
  ⟨Σ i : F.idx, Σ m : ℕ, Fin (Prefix.layer gs [F.term i] m).length,
    fun x => Prefix.scale ((x.2.1.factorial : ℝ)⁻¹) ((Prefix.layer gs [F.term x.1] x.2.1).get x.2.2)⟩

/-- **The integral transport of a new residual**, word by word: `layer gs [x] m` scaled by
`1/(m+1)!` (`Prefix.fresh_words`: they sum to `∫_0^1 e^{sA} x e^{-sA} ds`). -/
def integral (gs : List (Prefix.Generator L)) (x : Prefix.Regular L) : SFam L :=
  ⟨Σ m : ℕ, Fin (Prefix.layer gs [x] m).length,
    fun y => Prefix.scale (((y.1 + 1).factorial : ℝ)⁻¹) ((Prefix.layer gs [x] y.1).get y.2)⟩

end SFam

/-- **The words of a `Tail`**, one entry per word of the expansion of every rotation. -/
def tailFam {L N : ℕ} : Prefix.Tail L N → SFam L
  | .zero => SFam.empty L
  | .series words _ _ => SFam.series words
  | .rotate gs t => (tailFam t).rotate gs
  | .add t u => (tailFam t).add (tailFam u)

/-! ## The pending origins of the prefix, as families -/

/-- A prefix origin: its creation stage, its **origin record** (the soft letter, or the raw
residual `R_c = (1 − χ)c` of a selected `c`; `rule_spec.md` 1.3.2 (π1), (π2)), and its
descendants (the record itself and its transports (π3)) as a family. -/
structure POrig (L : ℕ) where
  born : ℕ
  seed : Prefix.Regular L
  fam : SFam L

section Pending
variable {L N : ℕ}

/-- Stage 0: the soft letters, each its own family (`Prefix.initial`'s pending list). -/
def pinit (mask : ℤ → Bool) (γ : ℝ) (ω : Disorder) (o : ℤ) (L : ℕ) : List (POrig L) :=
  ((Prefix.leaves γ ω o L).filter fun x => !mask (o + x.visit.lo)).map
    fun x => ⟨0, x, SFam.ofList [x]⟩

/-- Stage `j` on the pending families, beside `Prefix.advance χ n ω o j s`: every old origin is
rotated by the generators of stage `j`; every selected record `c` of degree `j` gives a new origin
with record `residual c` and its integral transport. -/
def pstep (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (j : ℕ) (s : Prefix.State L N)
    (ps : List (POrig L)) : List (POrig L) :=
  ps.map (fun p => { p with fam := p.fam.rotate (Prefix.generators χ n ω o j s) }) ++
    ((s.regular.filter (Prefix.select j)).map Prefix.offPart).map fun x =>
      ⟨j, Prefix.residual χ n ω o x,
        SFam.integral (Prefix.generators χ n ω o j s) (Prefix.residual χ n ω o x)⟩

/-- The pending families after `k` stages, beside `Prefix.run χ n N mask γ ω o L k`. -/
def prun (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ) (ω : Disorder) (o : ℤ)
    (L : ℕ) : ℕ → List (POrig L)
  | 0 => pinit mask γ ω o L
  | k + 1 => pstep χ n ω o (k + 1) (Prefix.run χ n N mask γ ω o L k) (prun χ n N mask γ ω o L k)

end Pending

/-! ## The prefix at the parameters of the run -/

section Prefix
variable (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)

/-- The number of prefix stages and the storage horizon: `a_0 − 1`, with `a_0 = P.a 1`. -/
def K : ℕ := P.a 1 - 1

/-- The frozen mask of the sample: hard iff `τ_0 ≤ |Γ_x|` ((X7)). -/
def mask : ℤ → Bool := Birth.Stage.hardMask n.τ0 ω

/-- **The prefix output** (`Prefix.run` with the run's cutoff `P.χ`, coupling `γ = P.γ`, `a_0 − 1`
stages). -/
def out : Prefix.State L (K P) := Prefix.run P.χ n (K P) (mask n ω) P.γ ω o L (K P)

/-- The pending origins of the prefix output, as families. -/
def origs : List (POrig L) := prun P.χ n (K P) (mask n ω) P.γ ω o L (K P)

/-- The regular records of degree `≥ a_0`: the stored list and the words of the tail. -/
def ordFam : SFam L := (SFam.ofList (out P n ω o L).regular).add (tailFam (out P n ω o L).tail)

end Prefix

/-! ## Records of the start state -/

section Rec
variable {L : ℕ}

/-- The sites of `Λ` in the one-site buffer `I^{±1}` of a visit: the booking (cells are sites). -/
def buf (I : Ival) : Finset (Fin L) := univ.filter fun i : Fin L => Prefix.InBuffer I i

/-- A sector enters the state iff it is nonzero and the left end of its visit is a site of `Λ`
(the second clause always holds for the prefix: `SB_workorder.md` S-1). -/
abbrev Keep (x : Prefix.Regular L) : Prop := x.value ≠ 0 ∧ ∃ y : Fin L, (y.val : ℤ) = x.visit.lo

/-- A pending sector enters iff it is nonzero and the left end of its origin record's visit is a
site of `Λ`. -/
abbrev KeepP (p : POrig L) (x : Prefix.Regular L) : Prop :=
  x.value ≠ 0 ∧ ∃ y : Fin L, (y.val : ℤ) = p.seed.visit.lo

/-- The anchor: the site at the left end of the visit. -/
def lo (x : Prefix.Regular L) (h : ∃ y : Fin L, (y.val : ℤ) = x.visit.lo) : Fin L :=
  Classical.choose h

/-- **Norm-tight weight** `α = ‖F‖ / Γ^p`. -/
def tw (P : Params) (x : Prefix.Regular L) : ℝ := ‖x.value‖ / P.Γ ^ x.degree

/-- The ordinary record of a sector with anchor `y`: grade = degree, booking `I^{±1} ∩ Λ`. -/
def rec (P : Params) (x : Prefix.Regular L) (y : Fin L) : Record L (Partition.single L).n :=
  ⟨x.value, x.degree, y, tw P x, buf x.visit⟩

end Rec

section State
variable (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)

/-- Index of the ordinary ledger. -/
abbrev OrdIdx : Type := {i : (ordFam P n ω o L).idx // Keep ((ordFam P n ω o L).term i)}

/-- An ordinary record from the stored list (`true`) or from the tail (`false`). -/
def isList (i : OrdIdx P n ω o L) : Bool :=
  Sum.isLeft (α := (SFam.ofList (out P n ω o L).regular).idx)
    (β := (tailFam (out P n ω o L).tail).idx) i.1

/-- Index of the positive atoms: the diagonal records `γ^j D_j`, `j < a_0` (1.3.4). -/
abbrev PosIdx : Type :=
  {i : Fin (out P n ω o L).diagonal.length // Keep ((out P n ω o L).diagonal.get i)}

/-- Index of the pending stock: an origin, and a kept member of its family. -/
abbrev PendIdx : Type :=
  Σ r : Fin (origs P n ω o L).length,
    {i : ((origs P n ω o L).get r).fam.idx //
      KeepP ((origs P n ω o L).get r) (((origs P n ω o L).get r).fam.term i)}

/-- The sector of a positive atom. -/
def posTerm (i : PosIdx P n ω o L) : Prefix.Regular L := (out P n ω o L).diagonal.get i.1

/-- The sector of a pending record. -/
def pendTerm (q : PendIdx P n ω o L) : Prefix.Regular L :=
  ((origs P n ω o L).get q.1).fam.term q.2.1

/-- The atoms: the bare terms of `boxHam` (as in `init`) and the positive atoms. -/
def atom : (Fin L ⊕ Fin (L + 1)) ⊕ PosIdx P n ω o L → Atom L (Partition.single L).n
  | .inl b => ⟨bareTerm ω o b, .bare b, (Partition.single L).meeting (bareSites b)⟩
  | .inr i => ⟨(posTerm P n ω o L i).value,
      .pos (posTerm P n ω o L i).degree (lo _ i.2.2) (tw P (posTerm P n ω o L i))
        (buf (posTerm P n ω o L i).visit),
      buf (posTerm P n ω o L i).visit⟩

/-- The pending records: grade = degree, anchor = left end of the origin record's visit,
`booking = base = ext = I_q^{±1} ∩ Λ`. -/
def pendEntry (q : PendIdx P n ω o L) : PRecord L (Partition.single L).n :=
  ⟨rec P (pendTerm P n ω o L q) (lo ((origs P n ω o L).get q.1).seed q.2.2.2),
    buf (pendTerm P n ω o L q).visit⟩

/-- **The PX state at clock 1** made from the prefix output. Registers: `N⁺(y,p)` = the weight of
the positive atoms at `(y,p)`, `N^R(y,p)` = the weight of the pending stock at `(y,p)` (nothing
was assigned to a table in the prefix; these are the least values `Hist` allows). -/
def startSt (plus : Config L) : State L where
  k := 1
  part := Partition.single L
  isPart := fun _ => false
  gate := fun _ => 1
  U := (out P n ω o L).U
  plus := plus
  aIdx := (Fin L ⊕ Fin (L + 1)) ⊕ PosIdx P n ω o L
  aFin := inferInstance
  atom := atom P n ω o L
  ord := ⟨OrdIdx P n ω o L, fun i => rec P ((ordFam P n ω o L).term i.1) (lo _ i.2.2)⟩
  pend := ⟨PendIdx P n ω o L, pendEntry P n ω o L⟩
  Npos := fun y p => ∑ j, (atom P n ω o L j).kind.posW y p
  Nres := fun y p => ∑' q, (pendEntry P n ω o L q).resW y p

/-! ## Origins and the register -/

/-- The origin of a prefix origin: `I_o = I^{±1} ∩ Λ` of its record, `n_o` its degree, `nz` iff
the record is nonzero. -/
def origOf (p : POrig L) : PW.Origin L :=
  ⟨buf p.seed.visit, p.seed.degree, decide (p.seed.value ≠ 0)⟩

/-- The prefix seeds `(I_o, n_o, nz)`, intervals in `ℤ`. -/
def seeds : List PP.Seed :=
  (origs P n ω o L).map fun p => ⟨ivOf (origOf L p).I, (origOf L p).n, (origOf L p).nz⟩

/-- The oracle of the prefix's register step: only the seeds are read (nothing is eligible). -/
def oracle : PP.Oracle := ⟨seeds P n ω o L, id, fun _ _ => false⟩

/-- **The register after the prefix**: PX clock 0's register step on the empty register with the
prefix seeds (G1 with requirement `a_0 = par.a 1`, G2; no birth: `RS.first_clock`). -/
def startReg (par : PP.RegParams) : PP.Reg :=
  (PP.strongRegLog (cfg par 0) (oracle P n ω o L) emptyReg).1

/-- The origins of the start state, all live; no waiting object or core yet (`geoView` adds them
from the register). -/
def geo0 : Geo L where
  oIdx := Fin (origs P n ω o L).length
  origin := fun r => origOf L ((origs P n ω o L).get r)
  live := fun _ => true
  wIdx := Empty
  wInt := fun e => e.elim
  wReq := fun e => e.elim
  cIdx := Empty
  core := fun e => e.elim
  tag := fun e => e.elim
  guard := fun e => e.elim

/-- **The start state** of the rule's run: the PX state at clock 1, the origins of the prefix, the
waiting objects and cores of the register after the prefix (`geoView`, nothing retired). -/
def start (par : PP.RegParams) (plus : Config L) : GState L where
  st := startSt P n ω o L plus
  geo := geoView (geo0 P n ω o L) (fun _ => false) (startReg P n ω o L par)
  orig := fun q => q.1

end State

end PX.SB
