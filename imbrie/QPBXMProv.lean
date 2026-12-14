import imbrie.QPRun

/-! # QPBXMProv · the provenance of the run's ledger (package BXD, skeleton, file 1 of 2)

Round QA (2026-12-07), design package **BXD**; design `BX_design.md`, work order
`BX_workorder.md`, log `QP_BXD_log.md`.

**The point of this file.** `QP_BX_log.md` §1 says the exposed tree of a term cannot be read off the
state because ledger entries carry no provenance. That is true of the *entries* and false of the
*indices*: along the run `PX.RP.runStW` the index types of the three ledgers are, by definition,

* ordinary: `({i // i ∉ sel} ⊕ OWord) ⊕ Rel` (unselected, ordinary word, released pending);
* pending: `Stay ⊆ (pend ⊕ (sel ⊕ RWord ⊕ QWord)) ⊕ ZWord`;
* atoms: `{j : aIdx ⊕ short // unassigned} ⊕ tIdx`;

and a word is a seed index with a tuple of accepted shells `(principal index, ShellIx atom index)`
of the state before the pass. So an index of the state after `j` steps *is* its provenance through
all earlier passes, and each entry is, definitionally, the rule's formula in the entries of the
previous state.
This is input S6 of `resolved_expansion.md` (exhaustion of the grammar) in Lean, with no shadow
run and no new invariant.

**Frozen here.** `PT` (provenance trees), `Prov Y` (a tree for every index of a `GState`),
`Prov.pass`, `Prov.step` (transport through the (ZN) weak pass and a gated step), `provW` /
`provAt` (the provenance of the run of a rule family). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QPBXM

/-! ## Provenance trees -/

/-- The shape of a shell index, without its connectors. -/
def shape {ι : Type} : ShellIx ι → ShellIx Unit
  | .base => .base
  | .oneL l _ => .oneL l ()
  | .oneR r _ => .oneR r ()
  | .mixD l r _ => .mixD l r ()
  | .mixBC l r _ _ => .mixBC l r () ()
  | .mixBE l r _ _ => .mixBE l r () ()

/-- **Constructors of the rule** (CP2-T §1 table, in the rule's own vocabulary). The children of a
node are listed in the comment. -/
inductive Con where
  /-- a record or atom of the start state `startY` (prefix output): no child -/
  | start
  /-- `g^d = pinch F_g` (a promoted atom, or the seed kind `diag`): `[g]` -/
  | diag
  /-- `g^off = F_g − g^d` (the principal of a shell, or the seed kind `off`): `[g]` -/
  | off
  /-- the residual `R_g` (`Weak.R`: `g^off + [Â_g, D]`, or `F_g` for a refused `g`): `[g]`.
  An aggregate-origin leaf of CP2-T §1: its internal sum is not exposed. -/
  | res
  /-- the seed kind `long`: `[g]` -/
  | long
  /-- a fine shell `Â_t` of shape `s` (cap and antisymmetrization included):
  `off-node of the principal :: connectors` -/
  | shell (s : ShellIx Unit)
  /-- an ordinary or `R`-word with `m` shells: `seed :: shells` (in the order of `Weak.nest`) -/
  | word (m : ℕ)
  /-- a word seeded by an old pending record: `seed :: shells` -/
  | qword (m : ℕ)
  /-- a (ZN) word (zero residual): `res-node of g :: shells` -/
  | zword (m : ℕ)
  /-- a table created by a strong step: no child (part of the frozen reference, CP2-T §1) -/
  | table

/-- **A provenance tree**: a constructor, the PX clock `X.k` of the state it was applied in, the
children. Carries, releases, rebookings and retirements add no node (CP2-T §1). -/
inductive PT where
  | node (c : Con) (k : ℕ) (kids : List PT)

/-- **The provenance of a state**: a tree for every ordinary record, pending record and atom. -/
structure Prov {L : ℕ} (Y : GState L) where
  ord : Y.st.ord.idx → PT
  pend : Y.st.pend.idx → PT
  atom : Y.st.aIdx → PT

/-- The start: every item is a `start` leaf. -/
def Prov.start {L : ℕ} (Y : GState L) : Prov Y where
  ord := fun _ => .node .start Y.st.k []
  pend := fun _ => .node .start Y.st.k []
  atom := fun _ => .node .start Y.st.k []

section Pass
variable {L : ℕ} (P : Params) {Y : GState L} (p : Prov Y)

/-- The tree of an accepted shell `(g, t)`: the off-diagonal part of its principal, then its
connectors in the order of `ShellIx.conns`. -/
def shellPT (x : Weak.AccIx P Y.st) : PT :=
  .node (.shell (shape x.1.2)) Y.st.k
    (.node .off Y.st.k [p.ord x.1.1] :: x.1.2.conns.map p.atom)

/-- The trees of the shells of a word, first applied first. -/
def shellsPT {m : ℕ} (ws : Fin m → Weak.AccIx P Y.st) : List PT :=
  (List.ofFn ws).map (shellPT P p)

/-- The tree of a seed of a PX word. -/
def seedPT (s : Weak.Seed P Y.st) : PT :=
  match s.1.2 with
  | .unsel => p.ord s.1.1
  | .diag => .node .diag Y.st.k [p.ord s.1.1]
  | .off => .node .off Y.st.k [p.ord s.1.1]
  | .res => .node .res Y.st.k [p.ord s.1.1]
  | .long => .node .long Y.st.k [p.ord s.1.1]

/-- The tree of a PX word. -/
def wordPT (w : Weak.Word P Y.st) : PT :=
  .node (.word w.1) Y.st.k (seedPT P p w.2.1.1 :: shellsPT P p w.2.1.2)

/-- Ordinary records after the pass: unselected records keep their tree; an ordinary word. -/
def passOrd : {i // i ∉ Weak.sel P Y.st} ⊕ OWord P Y.st → PT
  | .inl i => p.ord i.1
  | .inr w => wordPT P p w.1

/-- Pending records after the (ZN) pass: old ones, `R_g`, `R`-words, `q`-words, (ZN) words. -/
def passPend : (Y.st.pend.idx ⊕ NewIdx P Y.st) ⊕ ZWord P Y.st → PT
  | .inl (.inl q) => p.pend q
  | .inl (.inr (.inl i)) => .node .res Y.st.k [p.ord i.1]
  | .inl (.inr (.inr (.inl w))) => wordPT P p w.1
  | .inl (.inr (.inr (.inr w))) =>
      .node (.qword w.1) Y.st.k (p.pend w.seed :: shellsPT P p w.shells)
  | .inr z => .node (.zword z.1) Y.st.k (.node .res Y.st.k [p.ord z.seed] :: shellsPT P p z.shells)

/-- Atoms after the pass: old ones; the promoted `g^d` of a short `g`. -/
def passAtom : Y.st.aIdx ⊕ {i // i ∈ Weak.short P Y.st} → PT
  | .inl j => p.atom j
  | .inr i => .node .diag Y.st.k [p.ord i.1]

/-- **Provenance through the rule's weak pass** `gpassZ`. -/
def Prov.pass : Prov (gpassZ P Y) where
  ord := passOrd P p
  pend := passPend P p
  atom := passAtom P p

end Pass

section Step
variable {L : ℕ} {Z : GState L} (p : Prov Z) (g : GData Z)

/-- Ordinary records after a gated step: carried ones; released pending records. -/
def stepOrd : Z.st.ord.idx ⊕ g.Rel → PT
  | .inl i => p.ord i
  | .inr q => p.pend q.1

/-- Atoms after a gated step: unassigned ones; the new tables. -/
def stepAtom : {j // g.asgA j = none} ⊕ g.tIdx → PT
  | .inl j => p.atom j.1
  | .inr _ => .node .table (Z.st.k + 1) []

/-- **Provenance through a gated step** `GData.out`. -/
def Prov.step : Prov g.out where
  ord := stepOrd p g
  pend := fun q : g.Stay => p.pend q.1
  atom := stepAtom p g

end Step

/-! ## The run -/

section Run
variable {L : ℕ} (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)
  (Y0 : GState L) (R0 : PP.Reg)

/-- **The provenance of the rule's run** `runStW` from `(Y0, R0)`. -/
def provW : ∀ j : ℕ, Prov (runStW P par D gate Y0 R0 j).1
  | 0 => Prov.start Y0
  | j + 1 => ((provW j).pass P).step
      (safeDataZ P par D gate (runStW P par D gate Y0 R0 j).1 (runStW P par D gate Y0 R0 j).2)

end Run

/-- **The provenance of the canonical run of a rule family** (FROZEN): a tree for every index of
the state after `j` steps. -/
def provAt (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) : Prov (F.runAt γ ω L j).1 :=
  provW (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) j

end QPBXM
