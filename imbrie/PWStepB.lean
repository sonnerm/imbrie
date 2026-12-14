import imbrie.PWStepPres

/-! # PW · gated step, sub-batch B (frozen statements, `PW_workorder.md` batch S-b)

S-4, S-13, S-14, S-15: the geometry of extents and origins.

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

/-- S-4 **(J3) after the step, constant `s`**, including released records: by S6′ the cells
meeting `I_o` collapse into one, so `|rebook ext| ≤ 1 + s(p − n_o) ≤ s p` ((P3) reach form,
`n_o ≥ 1`). This replaces BSO's constant `10 s` (`rule_spec.md` 1.5). -/
theorem gstrong_j3 (hp : PendInter P Z) : J3 P g.outSt := by
  have hco : Z.st.part.Refines g.part := hg.strong.coarsen
  have h3 := hP.three_le_s
  refine ⟨?_, strong_j3_pos_nc P ω o g.toStrongData hI hg.strong⟩
  rintro (i | ⟨q, hqa, hqr⟩)
  · exact (Z.st.part.card_rebook_le hco _).trans (hI.j3ord i rfl)
  · show (Z.st.part.rebook g.part (Z.st.pend.entry q).base).card ≤ P.s * (Z.st.pend.entry q).grade
    obtain ⟨hret, -, -⟩ := hg.rel q hqr
    obtain ⟨c', hc'⟩ := hg.retCell _ hret
    have hn := hp.p3.npos q
    have hr := hp.p3.reach q
    have hsub : Z.st.part.rebook g.part (Z.st.pend.entry q).base ⊆
        {c'} ∪ Z.st.part.rebook g.part
          ((Z.st.pend.entry q).base \ Z.st.part.meeting (Z.ori q).I) := by
      intro c'' hc''
      obtain ⟨c, hcb, hcs⟩ := (Z.st.part.mem_rebook_iff hco).1 hc''
      by_cases hm : c ∈ Z.st.part.meeting (Z.ori q).I
      · obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hm).2
        rw [Finset.mem_inter] at hx
        have h1 : x ∈ g.part.cell c' := hc' hx.2
        have h2 : x ∈ g.part.cell c'' := hcs hx.1
        have : c' = c'' := by
          by_contra hne
          exact Finset.disjoint_left.1 (g.part.cell_disjoint hne) h1 h2
        simp [this]
      · exact Finset.mem_union_right _
          ((Z.st.part.mem_rebook_iff hco).2 ⟨c, Finset.mem_sdiff.2 ⟨hcb, hm⟩, hcs⟩)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h4 := Z.st.part.card_rebook_le hco
      ((Z.st.pend.entry q).base \ Z.st.part.meeting (Z.ori q).I)
    simp only [Finset.card_singleton] at hcard
    have h5 : 1 ≤ P.s * (Z.ori q).n := Nat.mul_pos (by omega) hn
    omega

/-- S-13 **(P2)** after the step (carried extent `rebook ext ⊇ ext`). -/
theorem gstrong_p2 (hp : PendInter P Z) : P2 g.out := by
  have hco : Z.st.part.Refines g.part := hg.strong.coarsen
  refine ⟨fun (q : g.Stay) => ?_, fun (q : g.Stay) => ?_, fun (q : g.Stay) => ?_⟩
  · have h : g.out.ori q = Z.ori q.1 := hg.origin' _
    rw [h]; exact hp.p2.ival q.1
  · have h : g.out.ori q = Z.ori q.1 := hg.origin' _
    rw [h]
    exact (hp.p2.sub q.1).trans (Z.st.part.phys_subset_rebook g.part _)
  · have h : g.out.ori q = Z.ori q.1 := hg.origin' _
    rw [h]; exact hp.p2.anchor q.1

/-- S-14 **(P3)** after the step: `rebook ext ∖ Σ′(I_o) ⊆ rebook (ext ∖ Σ(I_o))`. -/
theorem gstrong_p3 (hp : PendInter P Z) : P3 P g.out := by
  have hco : Z.st.part.Refines g.part := hg.strong.coarsen
  have hO : ∀ q : g.Stay, g.out.ori q = Z.ori q.1 := fun q => hg.origin' _
  refine ⟨fun (q : g.Stay) => ?_, fun (q : g.Stay) => ?_, fun (q : g.Stay) => ?_⟩
  · exact (hO q) ▸ hp.p3.npos q.1
  · exact (hO q) ▸ hp.p3.grade q.1
  · rw [hO q]
    have hr := hp.p3.reach q.1
    have hsub : (Z.st.part.rebook g.part (Z.st.pend.entry q.1).base) \
        g.part.meeting (Z.ori q.1).I ⊆ Z.st.part.rebook g.part
          ((Z.st.pend.entry q.1).base \ Z.st.part.meeting (Z.ori q.1).I) := by
      intro c' hc'
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hc'
      obtain ⟨c, hcb, hcs⟩ := (Z.st.part.mem_rebook_iff hco).1 h1
      refine (Z.st.part.mem_rebook_iff hco).2 ⟨c, Finset.mem_sdiff.2 ⟨hcb, fun hm => h2 ?_⟩, hcs⟩
      obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hm).2
      rw [Finset.mem_inter] at hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, Finset.mem_inter.2 ⟨hcs hx.1, hx.2⟩⟩
    have h4 := (Finset.card_le_card hsub).trans
      (Z.st.part.card_rebook_le hco
        ((Z.st.pend.entry q.1).base \ Z.st.part.meeting (Z.ori q.1).I))
    show ((Z.st.part.rebook g.part (Z.st.pend.entry q.1).base) \
        g.part.meeting (Z.ori q.1).I).card + P.s * (Z.ori q.1).n ≤ P.s * (Z.st.pend.entry q.1).grade
    omega

/-- S-15 size of origins after the step (cells only coarsen; every output origin is an old one,
`IsGated.onto`). -/
theorem gstrong_reg (hp : PendInter P Z) : RegBound P g.out := by
  intro o'
  obtain ⟨o0, rfl⟩ := hg.onto o'
  have h : g.geo'.origin (g.omap o0) = Z.geo.origin o0 := hg.origin' o0
  show (g.part.meeting (g.geo'.origin (g.omap o0)).I).card ≤ 10 * P.s * (g.geo'.origin (g.omap o0)).n
  rw [h]
  have hco : Z.st.part.Refines g.part := hg.strong.coarsen
  have h1 := hp.reg o0
  refine le_trans ?_ h1
  rw [← rebook_meeting hco]
  exact Z.st.part.card_rebook_le hco _

end T1S

end PX.PW
