import imbrie.PXTableNorm

/-! # PX · T1, strong step: the invariants (J0)–(J7) of `StrongData.out` (spec §4, T1) -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace PX

open MBL Matrix ImbrieModel

/-! ## Helpers: conjugation by a product of cell gates -/

section Helpers
variable {L : ℕ}

/-- The sites of the components of `l` meeting `S`, together with `S`. -/
def conjZone (l : List (BHComponents.Component L)) (S : Finset (Fin L)) : Finset (Fin L) :=
  S ∪ Finset.univ.filter fun i => ∃ x ∈ l, ¬ Disjoint x.1 S ∧ i ∈ x.1

theorem mul_star_unitary (V : unitaryGroup (Config L) ℂ) :
    (V : Op L) * star (V : Op L) = 1 := by
  simp

theorem star_mul_unitary (V : unitaryGroup (Config L) ℂ) :
    star (V : Op L) * (V : Op L) = 1 := by
  simp

theorem conj_supported (l : List (BHComponents.Component L)) (hs : BHComponents.Supported l)
    (hp : l.Pairwise fun x y => Disjoint x.1 y.1) {S : Finset (Fin L)} {A : Op L}
    (hA : MFI.SupportedOn S A) :
    MFI.SupportedOn (conjZone l S)
      ((BHComponents.gates l : Op L) * A * star (BHComponents.gates l : Op L)) := by
  induction l with
  | nil =>
    have : (BHComponents.gates ([] : List (BHComponents.Component L)) : Op L) = 1 := by
      simp [BHComponents.gates]
    rw [this, one_mul, star_one, mul_one]
    exact hA.mono Finset.subset_union_left
  | cons x l ih =>
    have hs' : BHComponents.Supported l := fun y hy => hs y (List.mem_cons_of_mem _ hy)
    have hp' := (List.pairwise_cons.1 hp)
    have ih' := ih hs' hp'.2
    have hg : (BHComponents.gates (x :: l) : Op L) = (x.2 : Op L) * (BHComponents.gates l : Op L) := by
      simp [BHComponents.gates]
    have hxs : MFI.SupportedOn x.1 (x.2 : Op L) := hs x (List.mem_cons_self)
    have key : (BHComponents.gates (x :: l) : Op L) * A * star (BHComponents.gates (x :: l) : Op L)
        = (x.2 : Op L) * ((BHComponents.gates l : Op L) * A * star (BHComponents.gates l : Op L))
          * star (x.2 : Op L) := by
      rw [hg, star_mul]; noncomm_ring
    rw [key]
    by_cases hd : Disjoint x.1 S
    · have hz : conjZone (x :: l) S = conjZone l S := by
        unfold conjZone
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons]
        constructor
        · rintro ⟨y, rfl | hy, hy2, hi⟩
          · exact absurd hd hy2
          · exact ⟨y, hy, hy2, hi⟩
        · rintro ⟨y, hy, hy2, hi⟩
          exact ⟨y, Or.inr hy, hy2, hi⟩
      rw [hz]
      have hdis : Disjoint x.1 (conjZone l S) := by
        unfold conjZone
        rw [Finset.disjoint_union_right]
        refine ⟨hd, ?_⟩
        rw [Finset.disjoint_left]
        intro i hi hi2
        obtain ⟨y, hy, -, hiy⟩ := (Finset.mem_filter.1 hi2).2
        exact Finset.disjoint_left.1 (hp'.1 y hy) hi hiy
      have hc : Commute (x.2 : Op L) ((BHComponents.gates l : Op L) * A *
          star (BHComponents.gates l : Op L)) :=
        BoundedMBL.commute_supported_disjoint hxs ih' hdis
      rw [hc.eq, mul_assoc, mul_star_unitary, mul_one]
      exact ih'
    · have hz : x.1 ⊆ conjZone (x :: l) S := by
        intro i hi
        unfold conjZone
        exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
          x, List.mem_cons_self, hd, hi⟩)
      have hz2 : conjZone l S ⊆ conjZone (x :: l) S := by
        intro i hi
        unfold conjZone at hi ⊢
        rcases Finset.mem_union.1 hi with h | h
        · exact Finset.mem_union_left _ h
        · obtain ⟨y, hy, hy2, hiy⟩ := (Finset.mem_filter.1 h).2
          exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, y,
            List.mem_cons_of_mem _ hy, hy2, hiy⟩)
      exact IntervalAverage.SupportedOn.mul'
        (IntervalAverage.SupportedOn.mul' (hxs.mono hz) (ih'.mono hz2))
        (IntervalAverage.SupportedOn.star' (hxs.mono hz))

theorem conj_isHermitian (T : unitaryGroup (Config L) ℂ) {A : Op L} (hA : A.IsHermitian) :
    ((T : Op L) * A * star (T : Op L)).IsHermitian := by
  have h : star A = A := hA
  show star ((T : Op L) * A * star (T : Op L)) = _
  rw [star_mul, star_mul, star_star, h]; noncomm_ring

theorem commute_conj {a g : Op L} {T : unitaryGroup (Config L) ℂ} (ha : star a = a)
    (hT : Commute a (T : Op L)) (hg : Commute a g) :
    Commute a ((T : Op L) * g * star (T : Op L)) := by
  have hT' : Commute a (star (T : Op L)) := by
    have := hT.star_star
    rwa [ha] at this
  exact (hT.mul_right hg).mul_right hT'

end Helpers

theorem rebook_meeting {L : ℕ} {P Q : Partition L} (hPQ : P.Refines Q) (S : Finset (Fin L)) :
    P.rebook Q (P.meeting S) = Q.meeting S := by
  ext c'
  rw [P.mem_rebook_iff hPQ]
  unfold Partition.meeting
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, ⟨x, hx⟩, hsub⟩
    rw [Finset.mem_inter] at hx
    exact ⟨x, Finset.mem_inter.2 ⟨hsub hx.1, hx.2⟩⟩
  · rintro ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    obtain ⟨c'', hc''⟩ := hPQ (P.cellOf x)
    have h1 := Q.cellOf_eq hx.1
    have h2 := Q.cellOf_eq (hc'' (P.mem_cellOf x))
    refine ⟨P.cellOf x, ⟨x, Finset.mem_inter.2 ⟨P.mem_cellOf x, hx.2⟩⟩, ?_⟩
    rw [← h1, h2]; exact hc''

theorem list_prod_supported {L : ℕ} {Z : Finset (Fin L)} (vs : List (unitaryGroup (Config L) ℂ))
    (h : ∀ V ∈ vs, MFI.SupportedOn Z (V : Op L)) : MFI.SupportedOn Z (vs.prod : Op L) := by
  induction vs with
  | nil => exact IntervalAverage.supportedOn_one Z
  | cons V vs ih =>
    have : ((V :: vs).prod : Op L) = (V : Op L) * (vs.prod : Op L) := by simp
    rw [this]
    exact IntervalAverage.SupportedOn.mul' (h V (by simp)) (ih fun W hW => h W (by simp [hW]))

namespace StrongData
variable {L : ℕ} {I : Inter L} (s : StrongData I)

theorem conjZone_sub (B : Finset (Fin I.st.part.n)) :
    conjZone (s.part.parts s.T) (I.st.part.phys B) ⊆ s.part.phys (I.st.part.rebook s.part B) := by
  intro i hi
  unfold conjZone at hi
  rcases Finset.mem_union.1 hi with h | h
  · exact I.st.part.phys_subset_rebook s.part B h
  · obtain ⟨x, hx, hd, hix⟩ := (Finset.mem_filter.1 h).2
    obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hx
    have hm : c' ∈ I.st.part.rebook s.part B := by
      unfold Partition.rebook Partition.meeting
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Finset.not_disjoint_iff_nonempty_inter.1 hd⟩
    exact s.part.cell_subset_phys hm hix

theorem conj_supp (hs : IsStrong s) {A : Op L} (B : Finset (Fin I.st.part.n))
    (hA : MFI.SupportedOn (I.st.part.phys B) A) :
    MFI.SupportedOn (s.part.phys (I.st.part.rebook s.part B))
      ((s.Tall : Op L) * A * star (s.Tall : Op L)) :=
  (conj_supported (s.part.parts s.T) (s.part.parts_supported _ hs.T_supp)
    (s.part.parts_pairwise _) hA).mono (s.conjZone_sub B)

end StrongData

/-! ## The invariants -/

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

section T1S
variable {I : Inter L} (s : StrongData I) (hP : P.Valid) (hI : InterWF P ω o I)
  (hs : IsStrong s) (hc : s.Clears)
include hP hI hs hc

theorem strong_j0 : J0 ω o s.out := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨h1, h2, h3⟩ := hI.j0.ord i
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
      show I.st.part.rebook s.part (I.st.atom j.1).book = s.part.meeting (bareSites src)
      rw [h2, rebook_meeting hs.coarsen]
    · change AtomKind.table _ _ = AtomKind.bare src at h
      cases h
  · rintro (j | τ) p x α I0 h
    · exact hI.j0.pos j.1 p x α I0 h
    · change AtomKind.table _ _ = AtomKind.pos p x α I0 at h
      cases h

theorem strong_j2 : J2 s.out := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨h1, h2, h3⟩ := hI.j2.ord i
    exact ⟨s.conj_supp hs _ h1, I.st.part.phys_subset_rebook s.part _ h2,
      I.st.part.rebook_isBooking h3⟩
  · intro q
    obtain ⟨h1, h2, h3, h4⟩ := hI.j2.pend q.1
    exact ⟨s.conj_supp hs _ h1, I.st.part.phys_subset_rebook s.part _ h2,
      I.st.part.rebook_isBooking h3, I.st.part.rebook_isBooking h4⟩
  · rintro (j | τ) p x α I0 h
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hI.j2.pos j.1 p x α I0 h
      refine ⟨h1.mono (I.st.part.phys_subset_rebook s.part _),
        I.st.part.phys_subset_rebook s.part _ h2, I.st.part.rebook_isBooking h3, h4, ?_⟩
      intro c' hc'
      obtain ⟨c, hcb, hsub⟩ := (I.st.part.mem_rebook_iff hs.coarsen).1 hc'
      obtain ⟨y, hy⟩ := h5 c hcb
      exact ⟨y, Finset.mem_inter.2 ⟨hsub (Finset.mem_inter.1 hy).1, (Finset.mem_inter.1 hy).2⟩⟩
    · change AtomKind.table _ _ = AtomKind.pos p x α I0 at h
      cases h

theorem strong_j4 : J4 P s.out := by
  refine ⟨fun i => hI.j4ord i, ?_⟩
  rintro (j | τ) p x α I0 h
  · exact hI.j4pos j.1 p x α I0 h
  · change AtomKind.table _ _ = AtomKind.pos p x α I0 at h
    cases h

theorem strong_j5 : J5 s.out := by
  have hT := fun j (hj : s.asgA j = none) => (hs.comm j hj).symm
  refine ⟨?_, ?_⟩
  · rintro (j | τ) src i h hn
    · refine commute_conj (hI.j0.atom_herm j.1) (hT j.1 j.2)
        (hI.j5.ord j.1 src i h fun hh => hn (hh.trans (I.st.part.phys_subset_rebook s.part _)))
    · change AtomKind.table _ _ = AtomKind.bare src at h
      cases h
  · rintro (j | τ) src q h hn
    · exact commute_conj (hI.j0.atom_herm j.1) (hT j.1 j.2)
        (hI.j5.pend j.1 src q.1 h fun hh => hn (hh.trans (I.st.part.phys_subset_rebook s.part _)))
    · change AtomKind.table _ _ = AtomKind.bare src at h
      cases h

theorem strong_j6 : J6 P s.out := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact (norm_unitary_conj s.Tall _).trans (hI.j6.ord i)
  · intro q
    exact (norm_unitary_conj s.Tall _).trans (hI.j6.pend q.1)
  · rintro (j | τ) p x α I0 h
    · exact hI.j6.pos j.1 p x α I0 h
    · change AtomKind.table _ _ = AtomKind.pos p x α I0 at h
      cases h
  · rintro (j | τ) K ρ h
    · exact hI.j6.table j.1 K ρ h
    · change AtomKind.table _ _ = AtomKind.table K ρ at h
      cases h
      exact table_norm_le P ω o s hs hI τ

theorem strong_j7 : J7 P s.out := by
  rintro (j | τ) p x α I0 h
  · exact hI.j7 j.1 p x α I0 h
  · change AtomKind.table _ _ = AtomKind.pos p x α I0 at h
    cases h

end T1S

end PX
