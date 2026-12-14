import imbrie.I1MPass

/-!
# I1MRun: `SInv` from the rule's well-formedness (worker T7, M-2)

* `sinv_of_wf`: `PX.WellFormed` (the rule's (J0)–(J10)) gives `SInv` (for a start that is a rule's state).

Log: `imbrie/I1M_log.md`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1MRun

open ImbrieModel PX I1MPass

variable {L : ℕ}

/-! ## `SInv` from the rule's well-formedness -/

/-- **The rule's invariants give `SInv`** ((J0) bare, (J2), (J5), (J8) table, (J9) diag of
`PX.WellFormed`). -/
theorem sinv_of_wf {P : PX.Params} {ω : Disorder} {o : ℤ} {X : State L} (h : WellFormed P ω o X) :
    SInv X where
  ord := fun i => ⟨(h.j2.ord i).1, (h.j2.ord i).2.2⟩
  pend := fun q => ⟨(h.j2.pend q).1, (h.j2.pend q).2.2.2⟩
  pos := fun j ⟨p, x, α, I0, hk⟩ => ⟨(h.j2.pos j p x α I0 hk).1, (h.j2.pos j p x α I0 hk).2.2.1⟩
  bare := fun j src hk => by
    obtain ⟨h1, h2⟩ := h.j0.bare j src hk
    rw [h1, h2]
    exact ⟨bareTerm_supported ω o src, X.part.subset_phys_meeting _⟩
  table := fun j ⟨K, ρ, hk⟩ => by
    obtain ⟨c, -, hc, -⟩ := h.j8.table j K ρ hk
    exact ⟨c, hc⟩
  j5o := fun j src i hk hout => h.j5.ord j src i hk hout
  j5p := fun j src q hk hout => h.j5.pend j src q hk hout
  diag := h.j9.diag

end I1MRun
