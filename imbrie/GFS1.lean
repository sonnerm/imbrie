import imbrie.GFDefs
import imbrie.I1OpStep

/-!
# GFS1 · S1 `roster_opStep`: the roster invariant through the strong step (GF round)

Work order `GF_workorder.md`, item S1; design `GF_design.md` §3.3. Log: `GF_S1_log.md`.

The step datum `stepData P D Z R' bs` is studied at a general register `R'` after the step, with
the three hypotheses of S1 written for `R'`:

* `hco : I1VCompose.Coarsen Z R'` (the old partition refines `sPart L R'`);
* `hcell`: the new cell of every birth is the clip of its guard `S`;
* `hCS`: `C ⊆ S` in `Λ`.

One lemma per clause of `Roster`:

* ordinary records, carried (`ordAnc`, `ordBk`, `ordJ3`, `ordPos` on `inl`) and released (on `inr`):
  a released record has a retired origin, `I_o ⊆ C ⊆ S`, and `S ∩ Λ` is one new cell, so the cells
  of its extent meeting `I_o` collapse into one (the model is `PWStepB.gstrong_j3`);
* positive atoms (`posBk`, `posJ3`): unassigned atoms are rebooked, new tables are not positive;
* pending bases (`pendBk`), `PendGF` (the staying records inject into the old ones);
* (P2), (P3) (origins carried by `geoView`, models `gstrong_p2`, `gstrong_p3`).

`roster_opStep'` is the statement of S1 (`GFStep.roster_opStep`), at `R' = cc (commitBs c F bs)`.
Nothing reads a value; `IsGated`/`InterWF` are not used.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.GF

open PX.PW PX.RS I1OpStep

variable {L : ℕ}

section S1
variable (P : Params) (D : Diag L) (Z : GState L) (R' : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv))

/-- The step datum of S1. -/
local notation "gS" => stepData P D Z R' bs

/-- `Coarsen` is (S1) `Refines`. -/
theorem s1_refines (hco : I1VCompose.Coarsen Z R') : Z.st.part.Refines (sPart L R') := hco

/-- The origin of a staying pending record in the output is its old origin. -/
theorem s1_ori (q : (gS).out.st.pend.idx) : (gS).out.ori q = Z.ori q.1 := rfl

/-- **A released record's origin lies in one new cell**: the origin is retired, so
`I_o ⊆ clip C ⊆ clip S`, and `clip S` is the new cell of the birth. -/
theorem s1_relCell
    (hcell : ∀ τ : TIx L bs, (sPart L R').cell (sCell R' bs τ) = clip L (I1VCompose.tS τ))
    (hCS : ∀ τ : TIx L bs, clip L (tC τ) ⊆ clip L (I1VCompose.tS τ))
    (q : Z.st.pend.idx) (hq : (gS).rel q = true) :
    ∃ c' : Fin (sPart L R').n, (Z.ori q).I ⊆ (sPart L R').cell c' := by
  have hq' : (decide (P.b Z.st.k ≤ (Z.st.pend.entry q).grade) && sRet Z bs (Z.orig q)) = true := hq
  rw [Bool.and_eq_true] at hq'
  have hr := hq'.2
  unfold sRet at hr
  obtain ⟨-, τ, hτ⟩ := of_decide_eq_true hr
  refine ⟨sCell R' bs τ, ?_⟩
  rw [hcell τ]
  exact hτ.trans (hCS τ)

/-! ### Ordinary records (carried and released) -/

/-- Anchors of ordinary records lie in their bookings. -/
theorem s1_ordAnc (hR : Roster P Z) (i : (gS).outSt.ord.idx) :
    ((gS).outSt.ord.entry i).anchor ∈ (gS).outSt.part.phys ((gS).outSt.ord.entry i).book := by
  rcases i with i | ⟨q, -, -⟩
  · show (Z.st.ord.entry i).anchor ∈
      (sPart L R').phys (Z.st.part.rebook (sPart L R') (Z.st.ord.entry i).book)
    exact Z.st.part.phys_subset_rebook _ _ (hR.st.ordAnc i)
  · show (Z.st.pend.entry q).anchor ∈
      (sPart L R').phys (Z.st.part.rebook (sPart L R') (Z.st.pend.entry q).base)
    exact Z.st.part.phys_subset_rebook _ _ ((hR.p2.sub q) (hR.p2.anchor q))

/-- Bookings of ordinary records are bookings. -/
theorem s1_ordBk (hR : Roster P Z) (i : (gS).outSt.ord.idx) :
    (gS).outSt.part.IsBooking ((gS).outSt.ord.entry i).book := by
  rcases i with i | ⟨q, -, -⟩
  · exact Z.st.part.rebook_isBooking (hR.st.ordBk i)
  · exact Z.st.part.rebook_isBooking (hR.st.pendBk q)

/-- Grades of ordinary records are positive. -/
theorem s1_ordPos (hR : Roster P Z) (i : (gS).outSt.ord.idx) :
    1 ≤ ((gS).outSt.ord.entry i).grade := by
  rcases i with i | ⟨q, -, -⟩
  · exact hR.st.ordPos i
  · show 1 ≤ (Z.st.pend.entry q).grade
    exact (hR.p3.npos q).trans (hR.p3.grade q)

/-- **(J3) for a released record** (model `PWStepB.gstrong_j3`): the cells of the extent meeting
`I_o` go into the one new cell containing `I_o`; the others are at most `s (p − n_o)`. -/
theorem s1_relJ3 (hP : P.Valid) (hR : Roster P Z) (hco : I1VCompose.Coarsen Z R')
    (q : Z.st.pend.idx) {c' : Fin (sPart L R').n} (hc' : (Z.ori q).I ⊆ (sPart L R').cell c') :
    (Z.st.part.rebook (sPart L R') (Z.st.pend.entry q).base).card ≤
      P.s * (Z.st.pend.entry q).grade := by
  have hco' := s1_refines Z R' hco
  have h3 := hP.three_le_s
  have hn := hR.p3.npos q
  have hr := hR.p3.reach q
  have hsub : Z.st.part.rebook (sPart L R') (Z.st.pend.entry q).base ⊆
      {c'} ∪ Z.st.part.rebook (sPart L R')
        ((Z.st.pend.entry q).base \ Z.st.part.meeting (Z.ori q).I) := by
    intro c'' hc''
    obtain ⟨c, hcb, hcs⟩ := (Z.st.part.mem_rebook_iff hco').1 hc''
    by_cases hm : c ∈ Z.st.part.meeting (Z.ori q).I
    · obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hm).2
      rw [Finset.mem_inter] at hx
      have h1 : x ∈ (sPart L R').cell c' := hc' hx.2
      have h2 : x ∈ (sPart L R').cell c'' := hcs hx.1
      have : c' = c'' := by
        by_contra hne
        exact Finset.disjoint_left.1 ((sPart L R').cell_disjoint hne) h1 h2
      exact Finset.mem_union_left _ (Finset.mem_singleton.2 this.symm)
    · exact Finset.mem_union_right _
        ((Z.st.part.mem_rebook_iff hco').2 ⟨c, Finset.mem_sdiff.2 ⟨hcb, hm⟩, hcs⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h4 := Z.st.part.card_rebook_le hco'
    ((Z.st.pend.entry q).base \ Z.st.part.meeting (Z.ori q).I)
  simp only [Finset.card_singleton] at hcard
  have h5 : 1 ≤ P.s * (Z.ori q).n := Nat.mul_pos (by omega) hn
  omega

/-- **(J3) for ordinary records**, carried and released. -/
theorem s1_ordJ3 (hP : P.Valid) (hR : Roster P Z) (hco : I1VCompose.Coarsen Z R')
    (hcell : ∀ τ : TIx L bs, (sPart L R').cell (sCell R' bs τ) = clip L (I1VCompose.tS τ))
    (hCS : ∀ τ : TIx L bs, clip L (tC τ) ⊆ clip L (I1VCompose.tS τ))
    (i : (gS).outSt.ord.idx) :
    ((gS).outSt.ord.entry i).book.card ≤ P.s * ((gS).outSt.ord.entry i).grade := by
  rcases i with i | ⟨q, -, hqr⟩
  · show (Z.st.part.rebook (sPart L R') (Z.st.ord.entry i).book).card ≤
      P.s * (Z.st.ord.entry i).grade
    exact (Z.st.part.card_rebook_le (s1_refines Z R' hco) _).trans (hR.st.ordJ3 i)
  · obtain ⟨c', hc'⟩ := s1_relCell P D Z R' bs hcell hCS q hqr
    exact s1_relJ3 P Z R' hP hR hco q hc'

/-! ### Positive atoms -/

/-- Positive atoms of the output are rebooked old positive atoms (new tables are not positive). -/
theorem s1_pos (j : (gS).outSt.aIdx) {p : ℕ} {x : Fin L} {α : ℝ} {I0 : Finset (Fin L)}
    (hj : ((gS).outSt.atom j).kind = .pos p x α I0) :
    ∃ j0 : Z.st.aIdx, (Z.st.atom j0).kind = .pos p x α I0 ∧
      ((gS).outSt.atom j).book = Z.st.part.rebook (sPart L R') (Z.st.atom j0).book := by
  rcases j with j | τ
  · exact ⟨j.1, hj, rfl⟩
  · exact absurd hj (by intro h; cases h)

theorem s1_posBk (hR : Roster P Z) (j : (gS).outSt.aIdx) (p : ℕ) (x : Fin L) (α : ℝ)
    (I0 : Finset (Fin L)) (hj : ((gS).outSt.atom j).kind = .pos p x α I0) :
    (gS).outSt.part.IsBooking ((gS).outSt.atom j).book := by
  obtain ⟨j0, hk, hb⟩ := s1_pos P D Z R' bs j hj
  rw [hb]
  exact Z.st.part.rebook_isBooking (hR.st.posBk j0 p x α I0 hk)

theorem s1_posJ3 (hR : Roster P Z) (hco : I1VCompose.Coarsen Z R') (j : (gS).outSt.aIdx) (p : ℕ)
    (x : Fin L) (α : ℝ) (I0 : Finset (Fin L)) (hj : ((gS).outSt.atom j).kind = .pos p x α I0) :
    ((gS).outSt.atom j).book.card ≤ P.s * p := by
  obtain ⟨j0, hk, hb⟩ := s1_pos P D Z R' bs j hj
  rw [hb]
  exact (Z.st.part.card_rebook_le (s1_refines Z R' hco) _).trans (hR.st.posJ3 j0 p x α I0 hk)

/-! ### Pending records: bases, finiteness per grade -/

theorem s1_pendBk (hR : Roster P Z) (q : (gS).outSt.pend.idx) :
    (gS).outSt.part.IsBooking ((gS).outSt.pend.entry q).base :=
  Z.st.part.rebook_isBooking (hR.st.pendBk q.1)

/-- **`PendGF`**: the staying records of grade `p` inject into the old records of grade `p`. -/
theorem s1_pendGF (hR : Roster P Z) (p : ℕ) :
    Set.Finite {q : (gS).outSt.pend.idx | ((gS).outSt.pend.entry q).grade = p} := by
  have hinj : Function.Injective (fun q : (gS).Stay => q.1) := fun a b h => Subtype.ext h
  exact (hR.st.pendGF p).preimage hinj.injOn

/-! ### (P2), (P3) -/

theorem s1_p2 (hR : Roster P Z) : P2 (gS).out := by
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
  · rw [s1_ori]; exact hR.p2.ival q.1
  · rw [s1_ori]
    exact (hR.p2.sub q.1).trans (Z.st.part.phys_subset_rebook (sPart L R') _)
  · rw [s1_ori]; exact hR.p2.anchor q.1

theorem s1_p3 (hR : Roster P Z) (hco : I1VCompose.Coarsen Z R') : P3 P (gS).out := by
  have hco' := s1_refines Z R' hco
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
  · rw [s1_ori]; exact hR.p3.npos q.1
  · rw [s1_ori]; exact hR.p3.grade q.1
  · rw [s1_ori]
    have hr := hR.p3.reach q.1
    have hsub : (Z.st.part.rebook (sPart L R') (Z.st.pend.entry q.1).base) \
        (sPart L R').meeting (Z.ori q.1).I ⊆ Z.st.part.rebook (sPart L R')
          ((Z.st.pend.entry q.1).base \ Z.st.part.meeting (Z.ori q.1).I) := by
      intro c' hc'
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hc'
      obtain ⟨c, hcb, hcs⟩ := (Z.st.part.mem_rebook_iff hco').1 h1
      refine (Z.st.part.mem_rebook_iff hco').2 ⟨c, Finset.mem_sdiff.2 ⟨hcb, fun hm => h2 ?_⟩, hcs⟩
      obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hm).2
      rw [Finset.mem_inter] at hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, Finset.mem_inter.2 ⟨hcs hx.1, hx.2⟩⟩
    have h4 := (Finset.card_le_card hsub).trans
      (Z.st.part.card_rebook_le hco'
        ((Z.st.pend.entry q.1).base \ Z.st.part.meeting (Z.ori q.1).I))
    show ((Z.st.part.rebook (sPart L R') (Z.st.pend.entry q.1).base) \
        (sPart L R').meeting (Z.ori q.1).I).card + P.s * (Z.ori q.1).n ≤
          P.s * (Z.st.pend.entry q.1).grade
    omega

/-! ### Assembly -/

/-- The roster invariant of the output of `stepData` at a general register after the step. -/
theorem roster_stepData (hP : P.Valid) (hR : Roster P Z) (hco : I1VCompose.Coarsen Z R')
    (hcell : ∀ τ : TIx L bs, (sPart L R').cell (sCell R' bs τ) = clip L (I1VCompose.tS τ))
    (hCS : ∀ τ : TIx L bs, clip L (tC τ) ⊆ clip L (I1VCompose.tS τ)) :
    Roster P (gS).out :=
  ⟨⟨s1_ordAnc P D Z R' bs hR, s1_ordBk P D Z R' bs hR,
      s1_ordJ3 P D Z R' bs hP hR hco hcell hCS, s1_ordPos P D Z R' bs hR,
      s1_posBk P D Z R' bs hR, s1_posJ3 P D Z R' bs hR hco, s1_pendBk P D Z R' bs hR,
      s1_pendGF P D Z R' bs hR⟩,
    s1_p2 P D Z R' bs hR, s1_p3 P D Z R' bs hR hco⟩

end S1

/-- **S1** (the statement of `GFStep.roster_opStep`). -/
theorem roster_opStep' (P : Params) (hP : P.Valid) (D : Diag L) (c : PP.StepCfg) (Z : GState L)
    (F : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv)) (h : Roster P Z)
    (hco : I1VCompose.Coarsen Z (cc (commitBs c F bs)))
    (hcell : ∀ τ : TIx L bs, (sPart L (cc (commitBs c F bs))).cell (sCell (cc (commitBs c F bs)) bs τ) =
      clip L (I1VCompose.tS τ))
    (hCS : ∀ τ : TIx L bs, clip L (tC τ) ⊆ clip L (I1VCompose.tS τ)) :
    Roster P (opStep P D c Z F bs).1 :=
  roster_stepData P D Z (cc (commitBs c F bs)) bs hP h hco hcell hCS

end PX.GF
