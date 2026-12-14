import imbrie.PXHistDefs
import imbrie.PXWeak

/-! # PW · the pending class: origins, the geometric register, the pending clauses

Design (`PW_log.md` §1): a parallel layer over the unchanged PX `State`. The pending stock of a
PX `State` is reused; its field `base` is read as the **extent** `ext` of D7.14 (a set of
consecutive current cells, rebooked at every step; `rule_spec.md` (X4)). What a pending record
needs beyond `State` lives beside it:

* `Origin`: an immutable site interval `I_o`, the creation grade `n_o`, and whether the origin
  was nonzero at creation (zero origins are kept as names, D7.15);
* `Geo`: the geometric register `𝔊` of `rule_spec.md` 1.2 — origins (with `live`), waiting
  objects (site interval, requirement), cores (quantum interval `K_P`, tag, frozen guard `S_P`);
* `GState`: a PX state, a register, and the origin of every pending record.

The operator clauses of a pending record are partly already in `WellFormed` with `base = ext`:
support on `I(ext)` and `ext` a booking are `(J2).pend`, (P5) is `(J5).pend`, (P6) is
`(J6).pend`, grade `≥ 1` is `(J0).pend`. The rest is here: `P2` (the origin part of (P2)),
`P3` (the reach form of `rule_spec.md` 1.2, as a count), `RegBound` (the size of an origin),
`O`, `W` (geometric). -/

noncomputable section
open scoped Classical

namespace PX.PW

open ImbrieModel

/-- An origin (D7.14, `rule_spec.md` 1.2): the fixed site interval `I_o`, the grade `n_o` of the
original record, and whether it was nonzero at creation (D7.15: zero origins are names). -/
structure Origin (L : ℕ) where
  I : Finset (Fin L)
  n : ℕ
  nz : Bool

/-- **The geometric register `𝔊`** (`rule_spec.md` 1.2; BSO (D2)). Index types are arbitrary;
nothing here is an operator. -/
structure Geo (L : ℕ) where
  /-- origins `𝒪`. -/
  oIdx : Type
  origin : oIdx → Origin L
  live : oIdx → Bool
  /-- waiting objects `𝒲`: a site interval and a requirement. -/
  wIdx : Type
  wInt : wIdx → Finset (Fin L)
  wReq : wIdx → ℕ
  /-- cores `𝒦`: quantum interval `K_P`, tag `t_P`, frozen guard `S_P`. -/
  cIdx : Type
  core : cIdx → Finset (Fin L)
  tag : cIdx → ℕ
  guard : cIdx → Finset (Fin L)

namespace Geo
variable {L : ℕ} (G : Geo L)

/-- The mass `m_U = max(|C_U|, ν_U)` of a waiting object. -/
def mass (w : G.wIdx) : ℕ := max (G.wInt w).card (G.wReq w)

/-- The empty register. -/
def empty (L : ℕ) : Geo L where
  oIdx := Empty
  origin := fun e => e.elim
  live := fun e => e.elim
  wIdx := Empty
  wInt := fun e => e.elim
  wReq := fun e => e.elim
  cIdx := Empty
  core := fun e => e.elim
  tag := fun e => e.elim
  guard := fun e => e.elim

end Geo

/-- **A state with its register** (`rule_spec.md` 1.2: `(X, 𝔊)`): every pending record has an
origin. The extent of pending record `q` is `(st.pend.entry q).base`. -/
structure GState (L : ℕ) where
  st : State L
  geo : Geo L
  orig : st.pend.idx → geo.oIdx

namespace GState
variable {L : ℕ} (Y : GState L)

/-- The origin data of a pending record. -/
def ori (q : Y.st.pend.idx) : Origin L := Y.geo.origin (Y.orig q)

/-- The PX intermediate-state wrapper: no seed set, no word with a pending seed (under W10′ no
ordinary word has a pending seed, so (S6) of `IsStrong` is vacuous: BSO 4, S6). -/
def inter : Inter L := ⟨Y.st, ∅, fun _ => none⟩

end GState

/-! ## The clauses -/

section Clauses
variable {L : ℕ} (P : Params) (Y : GState L)

/-- **(P2)**, origin part (BSO 5.2, `rule_spec.md` 1.2): `I_o` is a nonempty site interval inside
`I(ext_q)`, and the anchor lies in `I_o`. (Support of `F_q` on `I(ext_q)` and `ext_q` a booking:
`(J2).pend`.) -/
structure P2 : Prop where
  ival : ∀ q, PKOutputs.IsInterval (Y.ori q).I ∧ (Y.ori q).I.Nonempty
  sub : ∀ q, (Y.ori q).I ⊆ Y.st.part.phys (Y.st.pend.entry q).base
  anchor : ∀ q, (Y.st.pend.entry q).anchor ∈ (Y.ori q).I

/-- **(P3), reach form as a count** (`rule_spec.md` 1.2): `1 ≤ n_o ≤ p_q`, and the cells of `ext_q`
not meeting `I_o` number at most `s (p_q - n_o)` (written without subtraction). With (P2) and
`ext_q` consecutive, `ext_q` is `Σ(I_o)` plus at most `s(p_q − n_o)` consecutive cells on either
side: the reach form. -/
structure P3 : Prop where
  npos : ∀ q, 1 ≤ (Y.ori q).n
  grade : ∀ q, (Y.ori q).n ≤ (Y.st.pend.entry q).grade
  reach : ∀ q, ((Y.st.pend.entry q).base \ Y.st.part.meeting (Y.ori q).I).card +
    P.s * (Y.ori q).n ≤ P.s * (Y.st.pend.entry q).grade

/-- **Size of an origin** (S 6.21 at creation, BSO (P3)): the current cells meeting `I_o` number
at most `10 s n_o`. With `P3` this gives BSO's `|ext_q| ≤ 10 s p_q`, so the extent is never the
whole volume. -/
def RegBound : Prop :=
  ∀ o, (Y.st.part.meeting (Y.geo.origin o).I).card ≤ 10 * P.s * (Y.geo.origin o).n

/-- **(O)** (`rule_spec.md` 1.2): every pending record belongs to a live origin; every live origin
that was nonzero at creation has `I_o` inside one waiting interval. -/
structure O : Prop where
  live : ∀ q, Y.geo.live (Y.orig q) = true
  waits : ∀ o, Y.geo.live o = true → (Y.geo.origin o).nz = true →
    ∃ w, (Y.geo.origin o).I ⊆ Y.geo.wInt w

/-- **(W)** the waiting floor: in a state at clock `j + 1` every waiting mass exceeds `a_j`
(vacuous at clock `0`; with the prefix, `a_{-1} = a_pre`, a later port). -/
def W : Prop := ∀ j, Y.st.k = j + 1 → ∀ w, P.a j < Y.geo.mass w

/-- **(Of) the origin floor** (`rule_spec.md` 1.2 (Of), `pending_inventory.md` (H4)), with the floor
`f` as a parameter: every live origin has `n_o < f`. Between steps at clock `k` the floor is
`a_k` (`PendWF.ofl`); between the pass and the step it is `b_k` (`PendInter.ofl`). It separates
origin records (grade `= n_o`) from pending words (grade `> n_o`) in the count. -/
def OFloor (f : ℕ) : Prop := ∀ o, Y.geo.live o = true → (Y.geo.origin o).n < f

/-- **(Z)** (`rule_spec.md` 1.2 (Z)): every pending record of an origin that was zero at creation
is zero. It is what lets the floor lemma (`GRun.error_of_floor`) quantify over origins nonzero at
creation only. -/
def ZeroO : Prop := ∀ q, (Y.ori q).nz = false → (Y.st.pend.entry q).op = 0

/-- The pending clauses that `WellFormed` does not contain. (2026-12-06, second design round:
`ofl` and `zero` added, `PW_log.md` §9.) -/
structure PendWF : Prop where
  p2 : P2 Y
  p3 : P3 P Y
  reg : RegBound P Y
  o : O Y
  w : W P Y
  ofl : OFloor Y (P.a Y.st.k)
  zero : ZeroO Y

/-- **The inventory of a state with a pending class** (`pending_inventory.md` §3.1, 6.1): (J10),
and (ord⁺) ordinary records plus pending *words* (grade above the origin's) together are bounded
by `D_{k−1}^p`, and (res⁺) above the floor `a_k` the register `N^R` is bounded by `D_{k−1}^p`.
(J10) alone is not shown to be one-step inductive across a gated step (a release moves pending
weight, bounded only by `C_res (1+p)^5 D^p`, into the ordinary ledger); `J10G` is. -/
structure J10G : Prop where
  j10 : J10 P Y.st
  ordw : ∀ (y : Fin L) (p : ℕ) (s : Finset Y.st.ord.idx) (t : Finset Y.st.pend.idx),
    (∀ i ∈ s, (Y.st.ord.entry i).anchor = y ∧ (Y.st.ord.entry i).grade = p) →
    (∀ q ∈ t, (Y.st.pend.entry q).anchor = y ∧ (Y.st.pend.entry q).grade = p ∧ (Y.ori q).n < p) →
    ∑ i ∈ s, (Y.st.ord.entry i).weight + ∑ q ∈ t, (Y.st.pend.entry q).weight ≤
      P.Dprev Y.st.k ^ p
  resHi : ∀ y p, P.a Y.st.k ≤ p → Y.st.Nres y p ≤ P.Dprev Y.st.k ^ p

/-- **The inventory of an intermediate state** (after the pass at clock `k`, before the step; the
clock field is still `k`): the clauses of `J10G` with `D_k = Dprev (k+1)` and the floor `b_k`. -/
structure J10GI : Prop where
  ordw : ∀ (y : Fin L) (p : ℕ) (s : Finset Y.st.ord.idx) (t : Finset Y.st.pend.idx),
    (∀ i ∈ s, (Y.st.ord.entry i).anchor = y ∧ (Y.st.ord.entry i).grade = p) →
    (∀ q ∈ t, (Y.st.pend.entry q).anchor = y ∧ (Y.st.pend.entry q).grade = p ∧ (Y.ori q).n < p) →
    ∑ i ∈ s, (Y.st.ord.entry i).weight + ∑ q ∈ t, (Y.st.pend.entry q).weight ≤
      P.Dprev (Y.st.k + 1) ^ p
  Npos : ∀ y p, Y.st.Npos y p ≤ P.Dprev (Y.st.k + 1) ^ p
  Nres : ∀ y p, Y.st.Nres y p ≤ P.Cres * (1 + p) ^ 5 * P.Dprev (Y.st.k + 1) ^ p
  resHi : ∀ y p, P.b Y.st.k ≤ p → Y.st.Nres y p ≤ P.Dprev (Y.st.k + 1) ^ p

end Clauses

/-! ## History for states with a pending class -/

section GHist
variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

/-- **History of a gated state** (2026-12-06, `PW_log.md` §9.2). `Hist` with `pendFin : Finite
X.pend.idx` replaced by finiteness **per grade**: under W10′ the pending family contains words of
every length (`PW.rword_infinite`), so `Hist.pendFin` is false after a pass with a nonzero
residual that has an accepted shell. `Hist` itself (a PX structure used by proved theorems) is
unchanged; `GHist.dropPend` gives a `Hist` of the state without its
pending stock, through which the PX consumers of `Hist` that do not read the pending stock
(`hist_budget`) apply (`PWHist.ghist_budget`). -/
structure GHist (X : State L) : Prop where
  pendGF : ∀ p, Set.Finite {q | (X.pend.entry q).grade = p}
  posIval : ∀ j p x α I0, (X.atom j).kind = .pos p x α I0 → PKOutputs.IsInterval I0
  raw : ∃ R : RawLedger X, R.Good P ω o

end GHist

end PX.PW
