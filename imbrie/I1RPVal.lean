import imbrie.I1RLDefs

/-! # I1RPVal · values agreeing inside `K` along a local correspondence

Round `i1c`, worker Z6. Log `I1RP_log.md` §P-4.

**Source.** `formal_run.md` §7.2 Lemma RL clause (iv): `v_o^{H,μ}(ω) = v_o^{H′,μ′}(ω′)` when `x_Q(ω) = x_Q(ω′)`. A
`LocIso` compares metadata only; `ValAgree e` adds the values: corresponding atoms, ordinary records and pending
records inside `K` have **equal operators** (as matrices on `Config L`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1RPVal

open PX.PW I1RLDefs

variable {L : ℕ}

/-- **Values agree inside `K`** along a correspondence of names. -/
structure ValAgree {K : Finset (Fin L)} {Y Y' : GState L} (e : LocIso K Y Y') : Prop where
  atom : ∀ x : ASub K Y, (Y'.st.atom (e.ea x).1).op = (Y.st.atom x.1).op
  ord : ∀ i : OSub K Y, (Y'.st.ord.entry (e.eo i).1).op = (Y.st.ord.entry i.1).op
  pend : ∀ q : PSub K Y, (Y'.st.pend.entry (e.ep q).1).op = (Y.st.pend.entry q.1).op

end I1RPVal
