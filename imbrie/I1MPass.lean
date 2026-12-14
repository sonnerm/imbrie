import imbrie.I1MSupp
import imbrie.I1WPass

/-!
# I1MPass: the support invariant of `𝔚` and the completed pass (worker T7, task M-1, part 2)

`SInv X`: the operator-side invariants of the rule's states that the clauses (J0)/(J2)/(X2)/(P2) of
`I1TAdmOp.OpH` read, in the working frame, for a state `X` of `𝔚`: (J2) for ordinary records, pending
records (on their bases) and positive atoms, with consecutive bookings; every bare atom on its sites
inside its booking; every table inside one cell ((J8)); the bare buffer (J5) for ordinary and pending
records; every atom diagonal ((F-c)). It is the part of `PX.WellFormed` (J0, J2, J5, J8, J9.diag) that
supports need, WITHOUT norms, inventory or replay, so that it can hold along `𝔚` at an arbitrary
history.

* **`sinv_wstateZ_gen`**: a weak pass with EVERY primitive `π` with `I1MSupp.PrimOK` keeps `SInv`
  (primitive-generic, for the corrected split). New records: words (W10), residuals `R_g` (W8, with the
  completed `g^off = F − 𝒯F` and the completed shells), `R`-words, `q`-words (W10′), (ZN) words; new
  atoms: the promoted `𝒯(F_g)` (W11).
* `SInv.dich`: every atom commutes entrywise with `g^off` or lies in the base `B_g` (the input of
  `I1MSupp.R_supp`); `seed_supp`, `word_supp`, `seed_comm`, `word_comm`.
* `suppA_of`, `suppP_of`, `suppO_of`: the clauses `OpH.suppA`, `OpH.suppP`, `OpClock.suppO` from `SInv`.

Log: `imbrie/I1M_log.md`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace I1MPass

open PX I1WPass I1MSupp

variable {L : ℕ}

/-- **The support invariant of a state of `𝔚`** (working frame): (J2) for records, pending records and
positive atoms with consecutive bookings and bases, the bare atoms on their sites inside their bookings,
every table inside one cell ((J8)), the bare buffer (J5) for records and pending records, and every atom
diagonal ((F-c)). -/
structure SInv (X : State L) : Prop where
  ord : ∀ i, MFI.SupportedOn (X.part.phys (X.ord.entry i).book) (X.ord.entry i).op ∧
    X.part.IsBooking (X.ord.entry i).book
  pend : ∀ q, MFI.SupportedOn (X.part.phys (X.pend.entry q).base) (X.pend.entry q).op ∧
    X.part.IsBooking (X.pend.entry q).base
  pos : ∀ j, (X.atom j).IsPos → MFI.SupportedOn (X.part.phys (X.atom j).book) (X.atom j).op ∧
    X.part.IsBooking (X.atom j).book
  bare : ∀ j src, (X.atom j).kind = .bare src → MFI.SupportedOn (bareSites src) (X.atom j).op ∧
    bareSites src ⊆ X.part.phys (X.atom j).book
  table : ∀ j, (X.atom j).IsTable → ∃ c, MFI.SupportedOn (X.part.cell c) (X.atom j).op
  j5o : ∀ j src i, (X.atom j).kind = .bare src →
    ¬ bareSites src ⊆ X.part.phys (X.ord.entry i).book → Commute (X.atom j).op (X.ord.entry i).op
  j5p : ∀ j src q, (X.atom j).kind = .bare src →
    ¬ bareSites src ⊆ X.part.phys (X.pend.entry q).base → Commute (X.atom j).op (X.pend.entry q).op
  diag : ∀ j, (X.atom j).op.IsDiag

variable {X : State L}

theorem SInv.passSupp (h : SInv X) : PassSupp X :=
  ⟨h.ord, fun j hp => (h.pos j hp).2.2⟩

theorem disj_cell_phys (Pt : Partition L) {c : Fin Pt.n} {K : Finset (Fin Pt.n)} (hc : c ∉ K) :
    Disjoint (Pt.cell c) (Pt.phys K) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [Pt.mem_phys, Pt.cellOf_eq hx] at hx'
  exact hc hx'

theorem disj_phys (Pt : Partition L) {K K' : Finset (Fin Pt.n)} (h : Disjoint K K') :
    Disjoint (Pt.phys K) (Pt.phys K') := by
  rw [Finset.disjoint_left] at h ⊢
  intro x hx hx'
  rw [Partition.mem_phys] at hx hx'
  exact h hx hx'

/-- Every atom commutes entrywise with `g^off` or acts inside the base of `g`. -/
theorem SInv.dich (h : SInv X) (i : X.ord.idx) : AtomDich X i := by
  intro j
  have hF := (h.ord i).1
  have hbase : X.part.phys (X.ord.entry i).book ⊆ X.part.phys (Weak.base X i) :=
    X.part.phys_mono (book_sub_base' X i)
  rcases hk : (X.atom j).kind with src | ⟨p, x, α, I0⟩ | ⟨K, ρ⟩
  · obtain ⟨hs, -⟩ := h.bare j src hk
    by_cases hin : bareSites src ⊆ X.part.phys (X.ord.entry i).book
    · exact Or.inr ⟨_, hs, hin.trans hbase⟩
    · exact Or.inl (EC_of_comm (h.diag j) (h.j5o j src i hk hin))
  · obtain ⟨hs, -⟩ := h.pos j ⟨p, x, α, I0, hk⟩
    by_cases hm : ((X.atom j).book ∩ (X.ord.entry i).book).Nonempty
    · exact Or.inr ⟨_, hs, X.part.phys_mono ((pos_sub_layer X ⟨p, x, α, I0, hk⟩ hm).trans
        (layer_sub_base X i))⟩
    · refine Or.inl (EC_of_disj hF hs (disj_phys _ ?_))
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.not_nonempty_iff_eq_empty.mp hm
  · obtain ⟨c, hc⟩ := h.table j ⟨K, ρ, hk⟩
    by_cases hcb : c ∈ (X.ord.entry i).book
    · exact Or.inr ⟨_, hc, (X.part.cell_subset_phys hcb).trans hbase⟩
    · exact Or.inl (EC_of_disj hF hc (disj_cell_phys _ hcb))

/-! ## Seeds, words, residuals of the completed pass -/

section Words
variable (P : Params) (π : Prim X)

theorem seed_supp (hπ : PrimOK X π) (h : SInv X) (s : Seed P X (π)) :
    MFI.SupportedOn (X.part.phys (sBook P X (π) s)) (sOp P X (π) s) ∧
      X.part.IsBooking (sBook P X (π) s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  have hb : X.part.IsBooking (Weak.base X i) := base_booking (h.ord i).2 h.passSupp.pos
  have hbase : X.part.phys (X.ord.entry i).book ⊆ X.part.phys (Weak.base X i) :=
    X.part.phys_mono (book_sub_base' X i)
  cases κ
  · exact h.ord i
  · exact ⟨hπ.gd_supp i (h.ord i).1, (h.ord i).2⟩
  · exact ⟨(h.ord i).1.sub (hπ.gd_supp i (h.ord i).1), (h.ord i).2⟩
  · exact ⟨R_supp P hπ h.passSupp h.diag (h.dich i), hb⟩
  · exact ⟨(h.ord i).1.mono hbase, hb⟩

theorem sBook_sub (s : Seed P X (π)) :
    (X.ord.entry s.1.1).book ⊆ sBook P X (π) s := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact subset_rfl
  · exact subset_rfl
  · exact subset_rfl
  · exact book_sub_base' X i
  · exact book_sub_base' X i

/-- **Every word of the completed pass acts on its booking, a consecutive set of cells.** -/
theorem word_supp (hπ : PrimOK X π) (h : SInv X) (w : Word P X (π)) :
    MFI.SupportedOn (X.part.phys (wBook P X (π) w)) (wOp P X (π) w) ∧
      X.part.IsBooking (wBook P X (π) w) := by
  obtain ⟨hs, hsb⟩ := seed_supp P π hπ h w.2.1.1
  obtain ⟨h1, h2⟩ := nest_supp P π h.passSupp hπ w.1 w.2.1.2 _ _ hsb hs w.2.2.2
  exact ⟨WeakB.supp_smul _ h2, h1⟩

theorem seed_comm (hπ : PrimOK X π) (h : SInv X) (s : Seed P X (π)) {j : X.aIdx}
    {src : Fin L ⊕ Fin (L + 1)} (hj : (X.atom j).kind = .bare src)
    (hout : ¬ bareSites src ⊆ X.part.phys (sBook P X (π) s)) :
    Commute (X.atom j).op (sOp P X (π) s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  have hout' : ¬ bareSites src ⊆ X.part.phys (X.ord.entry i).book := fun hs =>
    hout (hs.trans (X.part.phys_mono (sBook_sub P π ⟨(i, κ), hv⟩)))
  have hF := h.j5o j src i hj hout'
  cases κ
  · exact hF
  · exact WeakB.commute_diag (h.diag j) (hπ.gd_diag i)
  · exact hF.sub_right (WeakB.commute_diag (h.diag j) (hπ.gd_diag i))
  · exact R_comm P hπ h.diag (h.diag j) hF
  · exact hF

theorem shells_EC (h : SInv X) {m : ℕ} (ws : Fin m → AccIx P X (π))
    {K : Finset (Fin X.part.n)} {j : X.aIdx} {src : Fin L ⊕ Fin (L + 1)}
    (hj : (X.atom j).kind = .bare src)
    (hout : ¬ bareSites src ⊆ X.part.phys (K ∪ univ.biUnion fun i => Weak.tBook X (ws i).1.1 (ws i).1.2)) :
    ∀ i, ShellA.EC (X.atom j).op (Weak.goff X (ws i).1.1) := by
  intro i
  refine EC_of_comm (h.diag j) (h.j5o j src _ hj fun hs => hout (hs.trans ?_))
  refine X.part.phys_mono ((book_sub_tBook X _ (ws i).1.2).trans ?_)
  exact subset_union_right.trans' (subset_biUnion_of_mem (fun i => Weak.tBook X (ws i).1.1 (ws i).1.2)
    (mem_univ i))

/-- **The bare buffer (J5) for every word of the completed pass.** -/
theorem word_comm (hπ : PrimOK X π) (h : SInv X) (w : Word P X (π)) {j : X.aIdx}
    {src : Fin L ⊕ Fin (L + 1)} (hj : (X.atom j).kind = .bare src)
    (hout : ¬ bareSites src ⊆ X.part.phys (wBook P X (π) w)) :
    Commute (X.atom j).op (wOp P X (π) w) := by
  have hs : ¬ bareSites src ⊆ X.part.phys (sBook P X (π) w.2.1.1) := fun hs =>
    hout (hs.trans (X.part.phys_mono subset_union_left))
  exact (nest_comm P π hπ (h.diag j) w.2.1.2 (shells_EC P π h w.2.1.2 hj hout) _
    (seed_comm P π hπ h w.2.1.1 hj hs)).smul_right _

end Words


/-! ## The completed pass keeps the invariant -/

section PassInv
variable (P : Params)

/-- **A pass with primitives `π` satisfying `PrimOK` keeps the support invariant** (primitive-generic: the
corrected split of worker T8 needs only `PrimOK`). -/
theorem sinv_wstateZ_gen (π : Prim X) (hπ : PrimOK X π) (h : SInv X) : SInv (wstateZ P X π) := by
  have hB : ∀ i, X.part.IsBooking (Weak.base X i) := fun i => base_booking (h.ord i).2 h.passSupp.pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | w)
    · exact h.ord i.1
    · exact word_supp P π hπ h w.1
  · rintro ((q | i | w | w) | z)
    · exact h.pend q
    · exact ⟨R_supp P hπ h.passSupp h.diag (h.dich i.1), hB i.1⟩
    · exact word_supp P π hπ h w.1
    · obtain ⟨h1, h2⟩ := nest_supp P π h.passSupp hπ w.1 w.2.1.2 _ _ (h.pend w.2.1.1).2
        (h.pend w.2.1.1).1 w.2.2.2
      exact ⟨WeakB.supp_smul _ h2, h1⟩
    · obtain ⟨h1, h2⟩ := nest_supp P π h.passSupp hπ z.1 z.2.1.2 _ _ (hB z.2.1.1.1)
        (R_supp P hπ h.passSupp h.diag (h.dich z.2.1.1.1)) z.2.2.2
      exact ⟨WeakB.supp_smul _ h2, h1⟩
  · rintro (j | ⟨i, hi⟩) hp
    · exact h.pos j hp
    · exact ⟨hπ.gd_supp i (h.ord i).1, (h.ord i).2⟩
  · rintro (j | ⟨i, hi⟩) src hk
    · exact h.bare j src hk
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hk
      cases hk
  · rintro (j | ⟨i, hi⟩) ht
    · exact h.table j ht
    · obtain ⟨K, ρ, hk⟩ := ht
      change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hk
      cases hk
  · rintro (j | ⟨i0, hi0⟩) src i hk hout
    · rcases i with i | w
      · exact h.j5o j src i.1 hk hout
      · exact word_comm P π hπ h w.1 hk hout
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hk
      cases hk
  · rintro (j | ⟨i0, hi0⟩) src q hk hout
    · rcases q with (q | i | w | w) | z
      · exact h.j5p j src q hk hout
      · exact R_comm P hπ h.diag (h.diag j) (h.j5o j src i.1 hk fun hs =>
          hout (hs.trans (X.part.phys_mono (book_sub_base' X i.1))))
      · exact word_comm P π hπ h w.1 hk hout
      · exact (nest_comm P π hπ (h.diag j) w.2.1.2 (shells_EC P π h w.2.1.2 hk hout) _
          (h.j5p j src w.2.1.1 hk fun hs => hout (hs.trans (X.part.phys_mono subset_union_left)))).smul_right _
      · exact (nest_comm P π hπ (h.diag j) z.2.1.2 (shells_EC P π h z.2.1.2 hk hout) _
          (R_comm P hπ h.diag (h.diag j) (h.j5o j src z.2.1.1.1 hk fun hs => hout (hs.trans
            (X.part.phys_mono ((book_sub_base' X z.2.1.1.1).trans subset_union_left)))))).smul_right _
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hk
      cases hk
  · rintro (j | ⟨i, hi⟩)
    · exact h.diag j
    · exact hπ.gd_diag i

end PassInv

/-! ## What `I1TAdmOp.OpH` reads, from the invariant -/

/-- (J0), (J2) for the bare and positive atoms (`OpH.suppA`). -/
theorem suppA_of (h : SInv X) (j : X.aIdx) (ht : ¬ (X.atom j).IsTable) :
    MFI.SupportedOn (X.part.phys (X.atom j).book) (X.atom j).op := by
  rcases hk : (X.atom j).kind with src | ⟨p, x, α, I0⟩ | ⟨K, ρ⟩
  · exact (h.bare j src hk).1.mono (h.bare j src hk).2
  · exact (h.pos j ⟨p, x, α, I0, hk⟩).1
  · exact absurd ⟨K, ρ, hk⟩ ht

/-- (J2) for the pending records (`OpH.suppP`). -/
theorem suppP_of (h : SInv X) (q : X.pend.idx) :
    MFI.SupportedOn (X.part.phys (X.pend.entry q).base) (X.pend.entry q).op := (h.pend q).1

/-- (J2) for the ordinary records (`OpClock.suppO`). -/
theorem suppO_of (h : SInv X) (i : X.ord.idx) :
    MFI.SupportedOn (X.part.phys (X.ord.entry i).book) (X.ord.entry i).op := (h.ord i).1

end I1MPass
