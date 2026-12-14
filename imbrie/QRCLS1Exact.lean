import imbrie.QRCLS1

/-! # QRCLS1Exact · two sites of one cell of `partOf L R.cells` (`ex_site_cases`)

The exactness chain `CellCoverF … 1 → ShadowF` that used to live here is in `imbrie_attic/_removed_decls/QRCLS1Exact.lean`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRCLS1

open PX.RS

section Geo2
variable {L : ℕ}

/-- Two sites of one cell of `partOf L R.cells`: equal, or both in one stored cell. -/
theorem ex_site_cases {R : PP.Reg} (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    {c : Fin (partOf L R.cells).n} {b x : Fin L} (hb : b ∈ (partOf L R.cells).cell c)
    (hx : x ∈ (partOf L R.cells).cell c) : x = b ∨ ∃ d ∈ R.cells, b ∈ clip L d ∧ x ∈ clip L d := by
  have hc : (partOf L R.cells).cellOf b = c := ((partOf L R.cells).cellOf_eq hb)
  by_cases hex : ∃ d ∈ R.cells, b ∈ clip L d
  · obtain ⟨d, hdc, hbd⟩ := hex
    right
    have h := partOf_stored L R.cells hd d hdc b hbd
    rw [hc] at h
    rw [h] at hx
    exact ⟨d, hdc, hbd, hx⟩
  · left
    push Not at hex
    have h := partOf_free L R.cells b hex
    rw [hc] at h
    rw [h] at hx
    exact Finset.mem_singleton.1 hx

end Geo2

end QRCLS1
