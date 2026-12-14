import imbrie.PWWeak
import imbrie.PXHistFlags

/-! # PW · the gated strong step as an abstract interface, and gated runs

`GData Z`: the data of a step on an intermediate `(X^w, 𝔊^w)` = the PX `StrongData` (partition
`𝒫′`, cell unitaries `T_{c′}`, new tables, assignment of atoms and pending records), plus the
**release** set `rel` (pending records moved to the ordinary ledger), the set `ret` of origins
retired at this step, and the output register `geo'` with the map `omap` of old origins into it.

`GData.out` (S5′, S9): ordinary records carried (`T · T*`, rebooked); released pending records
carried and booked on their rebooked extent; pending records neither assigned nor released stay
pending (carried, extent rebooked) with their origin; atoms and tables as `StrongData.out`.

`IsGated P g` (`rule_spec.md` 2.1, BSO §4): `IsStrong` of the underlying data ((S1)–(S4), (S8);
(S6) is vacuous under W10′), `FlagOk`, **S5′** (assigned: grade `< b`, origin retired; released:
grade `≥ b`, origin retired; every record of a retired origin leaves the pending class), **S6′**
(a retired origin's `I_o` lies in one new cell), and the register clauses (origins immutable,
liveness, (O), (W) of the output). No `Clears`. The gate, coalescence and stops are rule
decisions and are **not** in the interface (as `IsStrong` does not contain the forced rule).

Nothing assumes that a quantum interval `K_τ = tCore τ` is a union of old cells (M1 of
`rule_spec.md`): only the new **cell** is (S1). -/

noncomputable section
open scoped Classical

namespace PX.PW

open MBL ImbrieModel

/-- **The data of a gated step** on an intermediate `GState`. -/
structure GData {L : ℕ} (Z : GState L) extends StrongData Z.inter where
  /-- released pending records (grade `≥ b`, origin retired). -/
  rel : Z.st.pend.idx → Bool
  /-- origins retired at this step. -/
  ret : Z.geo.oIdx → Bool
  /-- the register after the step. -/
  geo' : Geo L
  omap : Z.geo.oIdx → geo'.oIdx

namespace GData
variable {L : ℕ} {Z : GState L} (g : GData Z)

/-- A released record in the ordinary ledger: carried, booked on its rebooked extent. -/
def relRec (q : Z.st.pend.idx) : Record L g.part.n where
  op := (g.Tall : Op L) * (Z.st.pend.entry q).op * star (g.Tall : Op L)
  grade := (Z.st.pend.entry q).grade
  anchor := (Z.st.pend.entry q).anchor
  weight := (Z.st.pend.entry q).weight
  book := Z.st.part.rebook g.part (Z.st.pend.entry q).base

/-- Pending records that stay pending. -/
abbrev Stay := {q : Z.st.pend.idx // g.asgQ q = none ∧ g.rel q = false}
/-- Released records. -/
abbrev Rel := {q : Z.st.pend.idx // g.asgQ q = none ∧ g.rel q = true}

/-- **The output state** (S5′, S9). -/
def outSt : State L where
  k := Z.st.k + 1
  part := g.part
  isPart := g.isPart
  gate := g.toStrongData.out.gate
  U := Z.st.U
  plus := g.plus
  aIdx := g.toStrongData.out.aIdx
  aFin := g.toStrongData.out.aFin
  atom := g.toStrongData.out.atom
  ord := ⟨Z.st.ord.idx ⊕ g.Rel, fun
    | .inl i => (Z.st.ord.entry i).carry Z.st.part g.part g.Tall
    | .inr q => g.relRec q.1⟩
  pend := ⟨g.Stay, fun q => (Z.st.pend.entry q.1).carry Z.st.part g.part g.Tall⟩
  Npos := Z.st.Npos
  Nres := Z.st.Nres

/-- **The output `(X′, 𝔊′)`**: the origin of a pending record is the image of its old origin. -/
def out : GState L := ⟨g.outSt, g.geo', fun q => g.omap (Z.orig q.1)⟩

end GData

/-- **The gated step** (`rule_spec.md` 1.5, 2.1; BSO §4 with S5′, S6′), as an interface. -/
structure IsGated (P : Params) {L : ℕ} {Z : GState L} (g : GData Z) : Prop where
  /-- (S1)–(S4), (S8) (and (S6), vacuous: `Z.inter` has no word with a pending seed). -/
  strong : IsStrong g.toStrongData
  /-- (S2′) singleton flags. -/
  flag : FlagOk g.toStrongData
  /-- **S5′**, assigned: grade `< b`, origin retired. -/
  asg : ∀ q τ, g.asgQ q = some τ →
    g.ret (Z.orig q) = true ∧ (Z.st.pend.entry q).grade < P.b Z.st.k
  /-- **S5′**, released: grade `≥ b`, origin retired, not assigned. -/
  rel : ∀ q, g.rel q = true →
    g.ret (Z.orig q) = true ∧ P.b Z.st.k ≤ (Z.st.pend.entry q).grade ∧ g.asgQ q = none
  /-- **S5′**, whole retirement: every record of a retired origin leaves the pending class. -/
  whole : ∀ q, g.ret (Z.orig q) = true → (g.asgQ q).isSome ∨ g.rel q = true
  /-- only live origins are retired. -/
  retLive : ∀ o, g.ret o = true → Z.geo.live o = true
  /-- **S6′**: a retired origin's interval lies in one new cell. -/
  retCell : ∀ o, g.ret o = true → ∃ c', (Z.geo.origin o).I ⊆ g.part.cell c'
  /-- the step creates no origin. -/
  onto : ∀ o', ∃ o, g.omap o = o'
  /-- origins are immutable names. -/
  origin' : ∀ o, g.geo'.origin (g.omap o) = Z.geo.origin o
  /-- liveness: live and not retired. -/
  live' : ∀ o, g.geo'.live (g.omap o) = (Z.geo.live o && !g.ret o)
  /-- (O) of the output, waiting part. -/
  waits' : ∀ o, g.geo'.live o = true → (g.geo'.origin o).nz = true →
    ∃ w, (g.geo'.origin o).I ⊆ g.geo'.wInt w
  /-- (W) of the output: every waiting mass exceeds `a_k` (BSO G-g). -/
  floor' : ∀ w, P.a Z.st.k < g.geo'.mass w

/-! ## Gated runs -/

/-- The initial state with the empty register (Definition 2.4; the prefix is a later port). -/
def ginit (P : Params) (ω : Disorder) (o : ℤ) (L : ℕ) (plus : Config L) : GState L where
  st := init P ω o L plus
  geo := Geo.empty L
  orig := fun q => (show Empty from q).elim

/-- **A gated run**: the initial state, then at every clock the weak pass W10′ and a gated step. -/
structure GRun (P : Params) (ω : Disorder) (o : ℤ) (L : ℕ) where
  plus : Config L
  st : ℕ → GState L
  step : ∀ k, GData (gpass P (st k))
  init : st 0 = ginit P ω o L plus
  next : ∀ k, st (k + 1) = (step k).out
  gated : ∀ k, IsGated P (step k)

/-! ## The wait register -/

section Wait
variable (P : Params) {L : ℕ} (Z : GState L)

/-- The register when nothing is committed: every live nonzero origin waits on its own interval
with requirement `b` (G1, and a raise of every older object to `b`, D7.10). Coalescence is not
performed: this is an instance of the interface, not the rule's G2. -/
def waitGeo : Geo L :=
  { Z.geo with
    wIdx := {o // Z.geo.live o = true ∧ (Z.geo.origin o).nz = true}
    wInt := fun o => (Z.geo.origin o.1).I
    wReq := fun _ => P.b Z.st.k }

end Wait

end PX.PW
