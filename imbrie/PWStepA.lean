import imbrie.PWStep
import imbrie.PXInvStrong

/-! # PW · gated step, sub-batch A (frozen statements, `PW_workorder.md` batch S-a)

S-1, S-3, S-5, S-8: typing, booking, floors, length.

Model every proof on the corresponding `strong_*` proof (PXInvStrong*). Statements frozen by the
designer; a worker may not change them. If one is false, report it with a counterexample. -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace PX.PW

open ImbrieModel

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

section T1S
variable {Z : GState L} (g : GData Z) (hP : P.Valid) (hI : InterWF P ω o Z.inter)
  (hg : IsGated P g)
include hP hI hg

/-- S-1 (J0) after the step (released records rebooked: `book ⊆ base` becomes the rebooked
extent; carried pending records keep `book ⊆ base` under `rebook`). -/
theorem gstrong_j0 : J0 ω o g.outSt := by
  have hs := hg.strong
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | q)
    · obtain ⟨h1, h2, h3⟩ := hI.j0.ord i
      exact ⟨conj_isHermitian _ h1, h2, h3⟩
    · obtain ⟨h1, h2, h3, -⟩ := hI.j0.pend q.1
      exact ⟨conj_isHermitian _ h1, h2, h3⟩
  · intro q
    obtain ⟨h1, h2, h3, h4⟩ := hI.j0.pend q.1
    exact ⟨conj_isHermitian _ h1, h2, h3, Partition.rebook_mono _ _ h4⟩
  · rintro (j | τ)
    · exact hI.j0.atom_herm j.1
    · exact conj_isHermitian _ (hs.herm τ)
  · rintro (j | τ) src h
    · obtain ⟨h1, h2⟩ := hI.j0.bare j.1 src h
      refine ⟨h1, ?_⟩
      show Z.inter.st.part.rebook g.part (Z.inter.st.atom j.1).book = g.part.meeting (bareSites src)
      rw [h2, rebook_meeting hs.coarsen]
    · change AtomKind.table _ _ = AtomKind.bare src at h
      cases h
  · rintro (j | τ) p x α I0 h
    · exact hI.j0.pos j.1 p x α I0 h
    · change AtomKind.table _ _ = AtomKind.pos p x α I0 at h
      cases h

/-- S-3 (J2) after the step: carried records by `conj_supp`; a released record is supported on
its rebooked extent and its anchor lies in it. -/
theorem gstrong_j2 : J2 g.outSt := by
  have hs := hg.strong
  have hc := hs.coarsen
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | q)
    · obtain ⟨h1, h2, h3⟩ := hI.j2.ord i
      exact ⟨g.toStrongData.conj_supp hs _ h1, Z.inter.st.part.phys_subset_rebook g.part _ h2,
        Z.inter.st.part.rebook_isBooking h3⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hI.j2.pend q.1
      have hb := (hI.j0.pend q.1).2.2.2
      exact ⟨g.toStrongData.conj_supp hs _ h1,
        Z.inter.st.part.phys_subset_rebook g.part _ (Z.inter.st.part.phys_mono hb h2),
        Z.inter.st.part.rebook_isBooking h4⟩
  · intro q
    obtain ⟨h1, h2, h3, h4⟩ := hI.j2.pend q.1
    exact ⟨g.toStrongData.conj_supp hs _ h1, Z.inter.st.part.phys_subset_rebook g.part _ h2,
      Z.inter.st.part.rebook_isBooking h3, Z.inter.st.part.rebook_isBooking h4⟩
  · rintro (j | τ) p x α I0 h
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hI.j2.pos j.1 p x α I0 h
      refine ⟨h1.mono (Z.inter.st.part.phys_subset_rebook g.part _),
        Z.inter.st.part.phys_subset_rebook g.part _ h2, Z.inter.st.part.rebook_isBooking h3, h4, ?_⟩
      intro c' hc'
      obtain ⟨c, hcb, hsub⟩ := (Z.inter.st.part.mem_rebook_iff hc).1 hc'
      obtain ⟨y, hy⟩ := h5 c hcb
      exact ⟨y, Finset.mem_inter.2 ⟨hsub (Finset.mem_inter.1 hy).1, (Finset.mem_inter.1 hy).2⟩⟩
    · change AtomKind.table _ _ = AtomKind.pos p x α I0 at h
      cases h

/-- S-5 (J4) after the step: released records have grade `≥ b` (S5′, `IsGated.rel`). -/
theorem gstrong_j4 : J4 P g.outSt := by
  refine ⟨?_, ?_⟩
  · rintro (i | q)
    · exact hI.j4ord i
    · exact (hg.rel q.1 q.2.2).2.1
  · rintro (j | τ) p x α I0 h
    · exact hI.j4pos j.1 p x α I0 h
    · change AtomKind.table _ _ = AtomKind.pos p x α I0 at h
      cases h

/-- S-8 (J7) (atoms as `StrongData.out`; `strong_j7`). -/
theorem gstrong_j7 : J7 P g.outSt := by
  rintro (j | τ) p x α I0 h
  · exact hI.j7 j.1 p x α I0 h
  · change AtomKind.table _ _ = AtomKind.pos p x α I0 at h
    cases h

end T1S

end PX.PW
