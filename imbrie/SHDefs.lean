import imbrie.RTWindow
import imbrie.SBDefs

/-! # SH · a hard site in every ordinary record's booking, along the rule's run: definitions

Design round `SH_workorder.md`, `SH_log.md`. The window `δ_g = r_{Q_g} ε^{κ p_g}` of the rule's weak
pass (W4ʰ, decision T) is positive as soon as the box `Q_g` contains a hard site
(`RT.window_pos_of_hard`, hypothesis `RT.HardBooked`). This package proves `HardBooked` along the
rule's run (`RP.runStW` from `SB.start`), by **route (A)**: no change of type. The argument is on
**bookings** (and, inside the prefix, on **visits**), which are monotone under every constructor:

* the prefix (`ImbrieModel.Prefix`): a bracket's visit is the hull of its factors' visits
  (`Prefix.bracket`), every other constructor (`scale`, `offPart`, `diagonalPart`, `invert`,
  `residual`) keeps the visit. A regular term starts from a hard letter (`Prefix.initial` filters
  the leaves by the mask), so its visit contains a hard site of `Λ`; a pending term of degree `≥ 2`
  contains a bracket with a generator, i.e. the visit of a regular term (`SHPrefix`);
* the weak pass (`RP.gpassZ`): every new booking (`Weak.wBook`, `Weak.base`, `QWord.ext`,
  `ZWord.ext`) contains the booking of an old ordinary record (the seed or a principal);
* any gated step (`PW.GData.out` under `PW.IsGated`): records are rebooked
  (`Partition.phys_subset_rebook`, no coarsening needed), released records are booked on their
  rebooked extent and have grade `≥ b ≥ 2`.

The pending clause is needed for the induction (a release turns a pending record into an ordinary
one) and is restricted to grade `≥ 2`: the pending record of a soft letter (grade 1) has no hard
site, and it is the only kind that has none.

Here: the predicates. Statements and proofs: `SHPrefix.lean` (the start), `SHPass.lean` (pass,
step, run), `SHRun.lean` (the run from the prefix and the consumers), `SHTest.lean` (non-vacuity). -/

noncomputable section
open scoped Classical

namespace PX.SH

open ImbrieModel PX.PW

/-! ## Hard sites of the state -/

section State
variable (τ0 : ℝ) (ω : Disorder) (o : ℤ) {L : ℕ}

/-- A site `x` of `Λ = Fin L` (absolute site `o + x`) is **hard**: `τ_0 ≤ |Γ_{o+x}|` ((X7)). -/
def Hard (x : Fin L) : Prop := τ0 ≤ |transverse ω (o + (x.val : ℤ))|

/-- A set of sites of `Λ` contains a hard site. -/
def HardIn (S : Finset (Fin L)) : Prop := ∃ x ∈ S, Hard τ0 ω o x

/-- **The invariant** `HardInv`: (ord) every ordinary record has a hard site in its physical
booking (this is `RT.HardBooked`, verbatim); (pend) every pending record of grade `≥ 2` has a hard
site in its physical extent (`base`). -/
structure HardInv (Y : GState L) : Prop where
  ord : RT.HardBooked τ0 ω o Y.st
  pend : ∀ q, 2 ≤ (Y.st.pend.entry q).grade →
    HardIn τ0 ω o (Y.st.part.phys (Y.st.pend.entry q).base)

end State

/-! ## Hard sites of prefix terms -/

section Prefix
variable (mask : ℤ → Bool) (o : ℤ) {L : ℕ}

/-- A prefix term (regular or generator) **carries a hard site**: its visit contains a site `y` of
`Λ` with `mask (o + y)`. -/
def HardT {b : Bool} (x : Prefix.Term L b) : Prop :=
  ∃ y : Fin L, x.visit.Mem (y.val : ℤ) ∧ mask (o + (y.val : ℤ)) = true

/-- Every word stored in a `Tail` carries a hard site. -/
def TailHard {N : ℕ} : Prefix.Tail L N → Prop
  | .zero => True
  | .series words _ _ => ∀ k, ∀ x ∈ words k, HardT mask o x
  | .rotate _ t => TailHard t
  | .add t u => TailHard t ∧ TailHard u

/-- **The prefix-level invariant**: every regular record, every diagonal record and every word of
the tail carries a hard site. -/
structure RunHard {N : ℕ} (s : Prefix.State L N) : Prop where
  regular : ∀ x ∈ s.regular, HardT mask o x
  diagonal : ∀ x ∈ s.diagonal, HardT mask o x
  tail : TailHard mask o s.tail

/-- **The pending-family invariant**: every member of degree `≥ 2` of the family of a prefix
origin carries a hard site. -/
def FamHard (p : SB.POrig L) : Prop :=
  ∀ i, 2 ≤ (p.fam.term i).degree → HardT mask o (p.fam.term i)

end Prefix

end PX.SH
