import imbrie.QPRun

/-! # QUBxTree · the actual expansion tree of a record of the canonical run (port of our `QPT2TreeDef`)

Round QA against upstream (2026-12-07), package **QUBx** (the structure of actual expansion trees for
`QXFinal2.Remaining2.count`). Log: `imbrie/QU_Bx_log.md` §1. Port of `QPT2TreeDef` of the worktree
`mblproof-i1` (same statements; `QPRun`, `PXWeak`, `PWWeak`, `RPDefs`, `RPZero` are identical in both
trees); the sort `Srt` of the grammar is defined here (upstream has no `QPT2CatTree`).

**What this file defines.** For every state `Y` reached by a run over the (ZN) pass `gpassZ`, a tree
for every ordinary record, every pending record and every atom of `Y` (`Trees Y`), built from the
run's own data, pass by pass:

* `passTrees`: the weak pass `RP.gpassZ` keeps the trees of the records it carries and makes, for
  every new record, the node the pass's index type names: a word (`Weak.Word`, `PW.QWord`,
  `RP.ZWord`) is a node `word c sk iv x seed gens` with its creation clock `c = Y.st.k`, its seed kind,
  its creation booking `iv` (sites), its anchor, the tree of its seed, and the list of its colleagues
  **in the order of the word** (`Fin m → Weak.AccIx`); a colleague (accepted shell `(g, t)`) is a node
  `gcons d iv x pr cs` with the shell kind `d`, its booking `Σ_t` (sites), the anchor `x_g`, the
  principal part `pr` (the off-diagonal split of `g`'s tree, or, for a crowded `g`, an opaque leaf at
  the paid grade `P_g`: CP2-T §1 "crowded output") and its connectors `cs` (the trees of the positive
  atoms of `t`). A residual `R_g` is an opaque leaf (CP2-T §1 "aggregate origin"); a promoted atom
  `g^d` is the diagonal split of `g`'s tree.
* `stepTrees`: a gated step (`PW.GData`) carries records unchanged (carry, rebooking and release are
  "the same physical record", CP2-T §1); a new table is an opaque leaf.
* `startTrees`: every record and atom of the start is an opaque leaf (reading R1 of the log: the
  canonical start `startY` stores the prefix outputs as roster sectors, not as trees).
* `runTreesW`, `runTrees`: along `RP.runStW` from any start, and along the canonical run
  `QPRun.RuleFam.runAt`.

**The clauses** (as predicates on trees): `AT.Chron` (a) chronology: every word has a clock below the
bound and its seed and colleagues have all their words at strictly earlier clocks; `AT.Fl` (b) the
colleague floor `g c ≤ mass` for every colleague of a word of clock `c`; `AT.Sh` the shape of the
catalogue grammar (leaves of mass `≥ 1`, at least one colleague per word, at most two connectors per
colleague); `AT.Geo` (d), the creation geometry of every colleague. They are proved along the run in
`QUBxTreeRun`. Nothing here is a hypothesis. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP

namespace QUBxTree

/-- The sorts of the grammar: coefficients, colleague lists, connector lists (at most `k`). -/
inductive Srt : Type
  | coef | gens | conns (k : ℕ)

/-- Kinds of opaque leaves: a record or atom of the start (prefix output), a residual `R_g`
(aggregate origin), the paid principal of a crowded shell (crowded output), a table. -/
inductive LK
  | start | res | crowd | table
  deriving DecidableEq

/-- Seed kinds of an actual word: the five of `Weak.SeedKind`, an old pending record (`QWord`), a
zero residual (`ZWord`). -/
inductive SK
  | unsel | diag | off | res | long | pend | zero
  deriving DecidableEq

/-- **The actual expansion tree.** `leaf k m c iv`: kind, mass, creation clock, creation interval;
`word c sk iv x seed gs`: creation clock, seed kind, creation booking (sites), anchor, seed, colleagues
(a `gcons` chain, in the order of the word); `gcons d iv x pr cs rest`: shell kind, booking `Σ_t`
(sites), anchor, principal part, connectors (a `ccons` chain); `split b y`: diagonal (`true`) or
off-diagonal (`false`) split. -/
inductive AT : Type
  | leaf (k : LK) (m c : ℕ) (iv : Finset ℕ)
  | word (c : ℕ) (sk : SK) (iv : Finset ℕ) (x : ℕ) (seed gs : AT)
  | gnil
  | gcons (d : ℕ) (iv : Finset ℕ) (x : ℕ) (pr cs rest : AT)
  | cnil
  | ccons (y rest : AT)
  | split (b : Bool) (y : AT)

namespace AT

/-- Masses add at words and colleagues and are kept by splits (CP2-T §1.1). -/
def mass : AT → ℕ
  | leaf _ m _ _ => m
  | word _ _ _ _ s g => s.mass + g.mass
  | gnil => 0
  | gcons _ _ _ p c r => p.mass + c.mass + r.mass
  | cnil => 0
  | ccons y r => y.mass + r.mass
  | split _ y => y.mass

/-- **(a) Chronology** (CP2-T §5.1 with creation clocks): every word has a clock `< b`, and the seed
and the colleagues (principals and connectors) of a word of clock `c` have all their words at
clocks `< c`. (The clause `ℓ < L`, `WF .coef ℓ s`, `WF .gens ℓ gs` of our T2A grammar `QPT2CatTree.Gram.WF`.) -/
def Chron : ℕ → AT → Prop
  | _, leaf .. => True
  | b, word c _ _ _ s g => c < b ∧ Chron c s ∧ Chron c g
  | _, gnil => True
  | b, gcons _ _ _ p cs r => Chron b p ∧ Chron b cs ∧ Chron b r
  | _, cnil => True
  | b, ccons y r => Chron b y ∧ Chron b r
  | b, split _ y => Chron b y

/-- **(b) The colleague floor** (CP2-T §5 l.423–428): every colleague of a word of clock `c` has mass
`≥ g c`; the second argument is the clock of the nearest word above. -/
def Fl (g : ℕ → ℕ) : ℕ → AT → Prop
  | _, leaf .. => True
  | _, word c _ _ _ s gs => Fl g c s ∧ Fl g c gs
  | _, gnil => True
  | c, gcons _ _ _ p cs r => g c ≤ p.mass + cs.mass ∧ Fl g c p ∧ Fl g c cs ∧ Fl g c r
  | _, cnil => True
  | c, ccons y r => Fl g c y ∧ Fl g c r
  | c, split _ y => Fl g c y

/-- **The shape of the grammar**: a coefficient is a leaf of mass `≥ 1`, a split of a coefficient, or
a word with a coefficient seed and at least one colleague; a colleague has a coefficient principal
and at most two coefficient connectors. -/
def Sh : Srt → AT → Prop
  | .coef, leaf _ m _ _ => 1 ≤ m
  | .coef, word _ _ _ _ s g => Sh .coef s ∧ Sh .gens g ∧ g ≠ gnil
  | .coef, split _ y => Sh .coef y
  | .gens, gnil => True
  | .gens, gcons _ _ _ p cs r => Sh .coef p ∧ Sh (.conns 2) cs ∧ Sh .gens r
  | .conns _, cnil => True
  | .conns (k + 1), ccons y r => Sh .coef y ∧ Sh (.conns k) r
  | _, _ => False

/-- **(d), the creation geometry of the colleagues** (CP2-T §2, §5 l.430–448): for every colleague of
a word of clock `c` and creation booking `W`, the colleague's anchor lies in its own booking, its
booking lies in `W`, has at most `Cph · mass` sites (the length screen), and its mass is `< ub c`.
The first two arguments are the clock and the booking of the nearest word above. -/
def Geo (Cph : ℝ) (ub : ℕ → ℕ) : ℕ → Finset ℕ → AT → Prop
  | _, _, leaf .. => True
  | _, _, word c _ iv _ s gs => Geo Cph ub c iv s ∧ Geo Cph ub c iv gs
  | _, _, gnil => True
  | c, W, gcons _ iv x p cs r => x ∈ iv ∧ iv ⊆ W ∧ (iv.card : ℝ) ≤ Cph * (p.mass + cs.mass) ∧
      p.mass + cs.mass < ub c ∧ Geo Cph ub c W p ∧ Geo Cph ub c W cs ∧ Geo Cph ub c W r
  | _, _, cnil => True
  | c, W, ccons y r => Geo Cph ub c W y ∧ Geo Cph ub c W r
  | c, W, split _ y => Geo Cph ub c W y

/-- The number of words of a tree. -/
def words : AT → ℕ
  | leaf .. => 0
  | word _ _ _ _ s g => s.words + g.words + 1
  | gnil => 0
  | gcons _ _ _ p c r => p.words + c.words + r.words
  | cnil => 0
  | ccons y r => y.words + r.words
  | split _ y => y.words

/-- The number of colleagues of a tree. -/
def gens : AT → ℕ
  | leaf .. => 0
  | word _ _ _ _ s g => s.gens + g.gens
  | gnil => 0
  | gcons _ _ _ p c r => p.gens + c.gens + r.gens + 1
  | cnil => 0
  | ccons y r => y.gens + r.gens
  | split _ y => y.gens

theorem Chron.mono : ∀ (t : AT) {b b' : ℕ}, b ≤ b' → Chron b t → Chron b' t
  | leaf .., _, _, _, _ => trivial
  | word _ _ _ _ _ _, _, _, hb, ⟨h1, h2, h3⟩ => ⟨lt_of_lt_of_le h1 hb, h2, h3⟩
  | gnil, _, _, _, _ => trivial
  | gcons _ _ _ p cs r, _, _, hb, ⟨h1, h2, h3⟩ =>
      ⟨Chron.mono p hb h1, Chron.mono cs hb h2, Chron.mono r hb h3⟩
  | cnil, _, _, _, _ => trivial
  | ccons y r, _, _, hb, ⟨h1, h2⟩ => ⟨Chron.mono y hb h1, Chron.mono r hb h2⟩
  | split _ y, _, _, hb, h => Chron.mono y hb h

end AT

/-! ## Building blocks -/

/-- The data of one colleague. -/
structure Gen where
  d : ℕ
  iv : Finset ℕ
  x : ℕ
  pr : AT
  cs : AT

/-- A list of colleagues as a `gcons` chain (order kept). -/
def gChain : List Gen → AT
  | [] => .gnil
  | g :: gs => .gcons g.d g.iv g.x g.pr g.cs (gChain gs)

/-- A list of connectors as a `ccons` chain. -/
def cChain : List AT → AT
  | [] => .cnil
  | y :: ys => .ccons y (cChain ys)

/-- The kind of a shell index (base, one-end left/right, mixed with one or two connectors). -/
def kcode {ι : Type} : ShellIx ι → ℕ
  | .base => 0
  | .oneL _ _ => 1
  | .oneR _ _ => 2
  | .mixD _ _ _ => 3
  | .mixBC _ _ _ _ => 4
  | .mixBE _ _ _ _ => 5

/-- The seed kind of a PX word. -/
def skOf : Weak.SeedKind → SK
  | .unsel => .unsel
  | .diag => .diag
  | .off => .off
  | .res => .res
  | .long => .long

variable {L : ℕ}

/-- The sites of a booking, as natural numbers. -/
def sitesN (X : State L) (B : Finset (Fin X.part.n)) : Finset ℕ :=
  (X.part.phys B).image fun i : Fin L => i.val

/-- **The trees of a state**: one tree per ordinary record, pending record and atom. -/
structure Trees (Y : GState L) where
  ord : Y.st.ord.idx → AT
  pend : Y.st.pend.idx → AT
  atom : Y.st.aIdx → AT

/-! ## The weak pass -/

section Pass
variable (P : Params) {Y : GState L} (T : Trees Y)

/-- The principal part of a shell of `g`: the paid principal `P_g` (an opaque leaf) if `g` is
crowded, else the off-diagonal split of `g`'s tree. -/
def prinT (i : Y.st.ord.idx) : AT :=
  if Weak.Crowded P Y.st i then
    .leaf .crowd (Weak.reset P Y.st i) Y.st.k (sitesN Y.st (Y.st.ord.entry i).book)
  else .split false (T.ord i)

/-- The colleague node of an accepted shell `(g, t)`. -/
def genOf (a : Weak.AccIx P Y.st) : Gen :=
  ⟨kcode a.1.2, sitesN Y.st (Weak.tBook Y.st a.1.1 a.1.2),
    ((Y.st.ord.entry a.1.1).anchor : ℕ), prinT P T a.1.1, cChain (a.1.2.conns.map T.atom)⟩

/-- The colleagues of a word, in the order of the word. -/
def gensOf {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) : AT :=
  gChain ((List.ofFn w).map (genOf P T))

/-- The seed of a PX word: the record itself (unselected, long), its diagonal or off-diagonal split,
or the residual `R_g` as an opaque leaf. -/
def seedT (s : Weak.Seed P Y.st) : AT :=
  match s.1.2 with
  | .unsel => T.ord s.1.1
  | .diag => .split true (T.ord s.1.1)
  | .off => .split false (T.ord s.1.1)
  | .res => .leaf .res (Y.st.ord.entry s.1.1).grade Y.st.k (sitesN Y.st (Weak.base Y.st s.1.1))
  | .long => T.ord s.1.1

/-- The node of a PX word (ordinary words and `R`-words). -/
def wordT (w : Weak.Word P Y.st) : AT :=
  .word Y.st.k (skOf w.2.1.1.1.2) (sitesN Y.st (Weak.wBook P Y.st w))
    ((Y.st.ord.entry w.2.1.1.1.1).anchor : ℕ) (seedT P T w.2.1.1) (gensOf P T w.2.1.2)

/-- The residual `R_g` of a selected record: an opaque leaf on its base. -/
def resT (i : {i // i ∈ Weak.sel P Y.st}) : AT :=
  .leaf .res (Y.st.ord.entry i.1).grade Y.st.k (sitesN Y.st (Weak.base Y.st i.1))

/-- The node of a word seeded by an old pending record (W10′). -/
def qwordT (w : QWord P Y.st) : AT :=
  .word Y.st.k .pend (sitesN Y.st w.ext) ((Y.st.pend.entry w.seed).anchor : ℕ)
    (T.pend w.seed) (gensOf P T w.shells)

/-- The node of a word of a zero residual ((ZN)). -/
def zwordT (z : ZWord P Y.st) : AT :=
  .word Y.st.k .zero (sitesN Y.st z.ext) ((Y.st.ord.entry z.seed).anchor : ℕ)
    (.leaf .res (Y.st.ord.entry z.seed).grade Y.st.k (sitesN Y.st (Weak.base Y.st z.seed)))
    (gensOf P T z.shells)

/-- Ordinary records after the pass: carried records keep their trees; new words. -/
def passOrd : (gpassZ P Y).st.ord.idx → AT
  | .inl i => T.ord i.1
  | .inr w => wordT P T w.1

/-- Pending records after the pass: old ones, residuals, `R`-words, `q`-words, (ZN) words. -/
def passPend : (gpassZ P Y).st.pend.idx → AT
  | .inl (.inl q) => T.pend q
  | .inl (.inr (.inl i)) => resT P i
  | .inl (.inr (.inr (.inl w))) => wordT P T w.1
  | .inl (.inr (.inr (.inr w))) => qwordT P T w
  | .inr z => zwordT P T z

/-- Atoms after the pass: old atoms, and the promoted `g^d` (diagonal split of `g`'s tree). -/
def passAtom : (gpassZ P Y).st.aIdx → AT
  | .inl j => T.atom j
  | .inr i => .split true (T.ord i.1)

/-- **The trees after the weak pass.** -/
def passTrees : Trees (gpassZ P Y) := ⟨passOrd P T, passPend P T, passAtom P T⟩

end Pass

/-! ## The gated step -/

section Step
variable {Z : GState L} (g : GData Z) (T : Trees Z)

/-- Ordinary records after the step: carried records and released pending records keep their
trees. -/
def stepOrd : g.out.st.ord.idx → AT
  | .inl i => T.ord i
  | .inr q => T.pend q.1

/-- Atoms after the step: unassigned atoms keep their trees; a new table is an opaque leaf. -/
def stepAtom : g.out.st.aIdx → AT
  | .inl j => T.atom j.1
  | .inr τ => .leaf .table 0 Z.st.k ((g.part.cell (g.tCell τ)).image fun i : Fin L => i.val)

/-- **The trees after a gated step.** -/
def stepTrees : Trees g.out := ⟨stepOrd g T, fun q => T.pend q.1, stepAtom g T⟩

end Step

/-- **The trees of a start**: opaque leaves (mass = grade, clock `0`). -/
def startTrees (Y0 : GState L) : Trees Y0 where
  ord i := .leaf .start (Y0.st.ord.entry i).grade 0 (sitesN Y0.st (Y0.st.ord.entry i).book)
  pend q := .leaf .start (Y0.st.pend.entry q).grade 0 (sitesN Y0.st (Y0.st.pend.entry q).base)
  atom j := .leaf .start (Y0.st.atom j).grade 0 (sitesN Y0.st (Y0.st.atom j).book)

/-! ## Along a run -/

section Run
variable (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L) (Y0 : GState L)
  (R0 : PP.Reg)

/-- **The trees along the rule's run with the (ZN) pass from `(Y0, R0)`** (`RP.runStW`). -/
def runTreesW : (j : ℕ) → Trees (runStW P par D gate Y0 R0 j).1
  | 0 => startTrees Y0
  | j + 1 => stepTrees (safeDataZ P par D gate (runStW P par D gate Y0 R0 j).1
      (runStW P par D gate Y0 R0 j).2) (passTrees P (runTreesW j))

end Run

/-- **The trees along the canonical run** `F.runAt γ ω L` (from `startY`, PX clock `j + 1`). The
actual expansion tree of a principal `i` selected at step `j` is `(runTrees F γ ω L j).ord i`. -/
def runTrees (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ) (j : ℕ) : Trees (F.runAt γ ω L j).1 :=
  runTreesW (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) j

end QUBxTree
