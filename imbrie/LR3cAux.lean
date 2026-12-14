import imbrie.LRDefs
import imbrie.I1MSupp
import imbrie.I1JPass
import imbrie.I1RLRun

/-! # LR3cAux · `MInv` through the (f3) pass (item LR3c)

Round LR, item LR3c. Log `LR_LR3c_log.md`.

`minv_gpassF'` is the statement of `LRInv.minv_gpassF`. The proof is generic in the refusal predicate
(`minv_cpass`): every clause of `MInv` and `InterOK` reads metadata only (bookings, grades, anchors, bases,
origins), and the pass `I1JPass.cpass P Y lng` builds these from metadata whatever `lng` is. The only clause
that reads the refusal is (J7) `posLen` for the promoted short records, which needs `¬ lng i → ¬ IsLongPhys`;
`IsLongF` has it by definition (W2 is a disjunct of the refusal).

No value invariant (J10, norms) is used.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.LR

open PX PX.PW I1JPass
open Finset

variable {L : ℕ}

/-! ## Bookings of words -/

section RetG
variable {n : ℕ} {A : Type} (tb : A → Finset (Fin n))

theorem retG_tail {K : Finset (Fin n)} {m : ℕ} (w : Fin (m + 1) → A) (h : I1QWord.RetG tb K w) :
    I1QWord.RetG tb (K ∪ tb (w 0)) (fun i : Fin m => w i.succ) := by
  intro i
  obtain ⟨y, hy⟩ := h i.succ
  refine ⟨y, ?_⟩
  rw [Finset.mem_inter] at hy ⊢
  refine ⟨hy.1, ?_⟩
  have := hy.2
  rw [Finset.mem_union] at this ⊢
  rcases this with h1 | h1
  · exact Or.inl (Finset.mem_union_left _ h1)
  · obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.1 h1
    rw [Finset.mem_filter] at hj
    cases j using Fin.cases with
    | zero => exact Or.inl (Finset.mem_union_right _ hyj)
    | succ j' =>
      refine Or.inr (Finset.mem_biUnion.2 ⟨j', ?_, hyj⟩)
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.1 hj.2⟩

theorem retG_zero {K : Finset (Fin n)} {m : ℕ} (w : Fin (m + 1) → A) (h : I1QWord.RetG tb K w) :
    (K ∩ tb (w 0)).Nonempty := by
  obtain ⟨y, hy⟩ := h 0
  refine ⟨y, ?_⟩
  rw [Finset.mem_inter] at hy ⊢
  refine ⟨?_, hy.1⟩
  rcases Finset.mem_union.1 hy.2 with h1 | h1
  · exact h1
  · obtain ⟨j, hj, _⟩ := Finset.mem_biUnion.1 h1
    exact absurd (Finset.mem_filter.1 hj).2 (Fin.not_lt_zero _)

theorem union_cons' {K : Finset (Fin n)} {m : ℕ} (w : Fin (m + 1) → A) :
    K ∪ univ.biUnion (fun i => tb (w i)) =
      (K ∪ tb (w 0)) ∪ univ.biUnion (fun i : Fin m => tb (w i.succ)) := by
  ext y
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ]
  tauto

/-- **A retained word over interval bookings is an interval.** -/
theorem ival_retG (htb : ∀ a, PV.IsIval (tb a)) :
    ∀ (m : ℕ) (w : Fin m → A) (K : Finset (Fin n)), PV.IsIval K → I1QWord.RetG tb K w →
      PV.IsIval (K ∪ univ.biUnion fun i => tb (w i)) := by
  intro m
  induction m with
  | zero =>
    intro w K hK _
    simpa using hK
  | succ m ih =>
    intro w K hK hR
    rw [union_cons' tb w]
    exact ih _ _ (ival_union hK (htb _) (retG_zero tb w hR)) (retG_tail tb w hR)

end RetG

section Pass
variable (P : Params) (X : State L) (lng : X.ord.idx → Prop)

theorem posIval_of_book {Y : GState L} (hb : I1RPShell.Book Y) : I1MSupp.PosIval Y.st :=
  fun j hj => (hb.pos j hj).2

theorem acc_shells (x : AccIx P X lng) : x.1.2 ∈ Weak.shells X x.1.1 :=
  (Finset.mem_filter.1 ((I1JNat.mem_accSet P X lng x.1).1 x.2).2).1

theorem tBook_booking_acc (hb : ∀ i, X.part.IsBooking (X.ord.entry i).book) (hpos : I1MSupp.PosIval X)
    (x : AccIx P X lng) : X.part.IsBooking (Weak.tBook X x.1.1 x.1.2) :=
  I1MSupp.tBook_booking (hb _) hpos (acc_shells P X lng x)

theorem sBook_booking (hb : ∀ i, X.part.IsBooking (X.ord.entry i).book) (hpos : I1MSupp.PosIval X)
    (s : Seed P X lng) : X.part.IsBooking (sBook P X lng s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact hb i
  · exact hb i
  · exact hb i
  · exact I1MSupp.base_booking (hb i) hpos
  · exact I1MSupp.base_booking (hb i) hpos

theorem book_sub_sBook (s : Seed P X lng) : (X.ord.entry s.1.1).book ⊆ sBook P X lng s := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact subset_rfl
  · exact subset_rfl
  · exact subset_rfl
  · exact I1MSupp.book_sub_base' X i
  · exact I1MSupp.book_sub_base' X i

theorem booking_retK (hb : ∀ i, X.part.IsBooking (X.ord.entry i).book) (hpos : I1MSupp.PosIval X)
    {m : ℕ} (w : Fin m → AccIx P X lng) (K : Finset (Fin X.part.n)) (hK : X.part.IsBooking K)
    (hR : RetK P X lng K w) :
    X.part.IsBooking (K ∪ univ.biUnion fun i => Weak.tBook X (w i).1.1 (w i).1.2) :=
  ⟨hK.1.mono Finset.subset_union_left,
    ival_retG (fun x : AccIx P X lng => Weak.tBook X x.1.1 x.1.2)
      (fun x => (tBook_booking_acc P X lng hb hpos x).2) m w K hK.2 hR⟩

theorem wBook_booking (hb : ∀ i, X.part.IsBooking (X.ord.entry i).book) (hpos : I1MSupp.PosIval X)
    (w : Word P X lng) : X.part.IsBooking (wBook P X lng w) :=
  booking_retK P X lng hb hpos w.2.1.2 _ (sBook_booking P X lng hb hpos w.2.1.1) w.2.2.2

theorem book_sub_wBook (w : Word P X lng) : (X.ord.entry w.2.1.1.1.1).book ⊆ wBook P X lng w :=
  (book_sub_sBook P X lng w.2.1.1).trans Finset.subset_union_left

theorem rword_sBook (w : RWord P X lng) : sBook P X lng w.1.2.1.1 = Weak.base X w.1.2.1.1.1.1 := by
  obtain ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hw⟩⟩, hk⟩ := w
  cases κ <;> simp [PW.OrdKind] at hk <;> rfl

/-! ## Graded finiteness of the ordinary ledger -/

theorem gf_cpass (hV : P.Valid) (hG : X.GradedFinite) : (wstateZ P X lng).GradedFinite := by
  intro p
  have hseed : ∀ q, Set.Finite {s : Seed P X lng | (X.ord.entry s.1.1).grade ≤ q} := by
    intro q
    have hf : Set.Finite ({i | (X.ord.entry i).grade ≤ q} ×ˢ (Set.univ : Set Weak.SeedKind)) :=
      (State.finite_grade_le X hG q).prod (Set.toFinite _)
    refine (hf.preimage (f := fun s : Seed P X lng => s.1) Subtype.val_injective.injOn).subset ?_
    intro s hs
    exact ⟨hs, Set.mem_univ _⟩
  have hword : Set.Finite {w : Word P X lng | wGrade P X lng w = p} :=
    I1QWord.WordT.finite_grade (S := Seed P X lng) (A := AccIx P X lng)
      (K := fun s => sBook P X lng s) (tb := fun x => Weak.tBook X x.1.1 x.1.2)
      (fun s => (X.ord.entry s.1.1).grade) (fun x => Weak.tGrade P X x.1.1 x.1.2)
      (fun x => I1JIso.one_le_tGrade hV X lng x) hseed p
  have hO : Set.Finite {w : OWord P X lng | wGrade P X lng w.1 = p} :=
    hword.preimage (f := fun w : OWord P X lng => w.1) Subtype.val_injective.injOn
  have hleft : Set.Finite {i : {i // i ∉ Weak.sel P X} | (X.ord.entry i.1).grade = p} :=
    (hG p).preimage (f := fun i : {i // i ∉ Weak.sel P X} => i.1) Subtype.val_injective.injOn
  refine ((hleft.image Sum.inl).union (hO.image Sum.inr)).subset ?_
  rintro (i | w) hi
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr ⟨w, hi, rfl⟩

end Pass

/-! ## The invariant through the pass, for every refusal -/

section Main
variable (P : Params) (Y : GState L) (lng : Y.st.ord.idx → Prop)

theorem book_cpass (h : I1RPShell.Book Y) : I1RPShell.Book (cpass P Y lng) := by
  have hpos := posIval_of_book h
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | w)
    · exact h.ord i.1
    · exact wBook_booking P Y.st lng h.ord hpos w.1
  · rintro (i | w)
    · exact h.anchor i.1
    · exact Y.st.part.phys_mono (book_sub_wBook P Y.st lng w.1) (h.anchor _)
  · rintro (j | i) hj
    · exact h.pos j hj
    · exact h.ord i.1

theorem bb_cpass (h : ∀ q, (Y.st.pend.entry q).book ⊆ (Y.st.pend.entry q).base) :
    ∀ q, ((cpass P Y lng).st.pend.entry q).book ⊆ ((cpass P Y lng).st.pend.entry q).base := by
  rintro ((q | i | w | w) | z)
  · exact h q
  · exact I1MSupp.book_sub_base' Y.st i.1
  · exact subset_rfl
  · exact subset_rfl
  · exact subset_rfl

theorem p2_cpass (h : I1RPShell.Book Y) (h2 : PW.P2 Y) : PW.P2 (cpass P Y lng) := by
  have hpos := posIval_of_book h
  have hbase : ∀ i, (Y.st.part.IsBooking (Weak.base Y.st i)) := fun i =>
    I1MSupp.base_booking (h.ord i) hpos
  have hanc : ∀ i, (Y.st.ord.entry i).anchor ∈ Y.st.part.phys (Weak.base Y.st i) := fun i =>
    Y.st.part.phys_mono (I1MSupp.book_sub_base' Y.st i) (h.anchor i)
  refine ⟨?_, ?_, ?_⟩
  · rintro ((q | i | w | w) | z)
    · exact h2.ival q
    · exact ⟨Y.st.part.phys_interval (hbase _), Y.st.part.phys_nonempty (hbase _).1⟩
    · exact ⟨Y.st.part.phys_interval (hbase _), Y.st.part.phys_nonempty (hbase _).1⟩
    · exact h2.ival w.2.1.1
    · exact ⟨Y.st.part.phys_interval (hbase _), Y.st.part.phys_nonempty (hbase _).1⟩
  · rintro ((q | i | w | w) | z)
    · exact h2.sub q
    · exact subset_rfl
    · show Y.st.part.phys (Weak.base Y.st w.1.2.1.1.1.1) ⊆ Y.st.part.phys (wBook P Y.st lng w.1)
      unfold wBook
      rw [rword_sBook P Y.st lng w]
      exact Y.st.part.phys_mono Finset.subset_union_left
    · exact (h2.sub w.2.1.1).trans (Y.st.part.phys_mono Finset.subset_union_left)
    · exact Y.st.part.phys_mono Finset.subset_union_left
  · rintro ((q | i | w | w) | z)
    · exact h2.anchor q
    · exact hanc i.1
    · exact hanc _
    · exact h2.anchor w.2.1.1
    · exact hanc _

theorem pendBk_cpass (h : I1RPShell.Book Y) (hpb : PendBk Y) : PendBk (cpass P Y lng) := by
  have hpos := posIval_of_book h
  rintro ((q | i | w | w) | z)
  · exact hpb q
  · show Y.st.part.IsBooking (Weak.base Y.st i.1)
    exact I1MSupp.base_booking (h.ord i.1) hpos
  · show Y.st.part.IsBooking (wBook P Y.st lng w.1)
    exact wBook_booking P Y.st lng h.ord hpos w.1
  · show Y.st.part.IsBooking (qExt P Y.st lng w)
    exact booking_retK P Y.st lng h.ord hpos w.2.1.2 _ (hpb w.2.1.1) w.2.2.2
  · show Y.st.part.IsBooking (zExt P Y.st lng z)
    exact booking_retK P Y.st lng h.ord hpos z.2.1.2 _
      (I1MSupp.base_booking (h.ord z.2.1.1.1) hpos) z.2.2.2

theorem pendGF_cpass (hV : P.Valid) (hpf : PendGF Y) : PendGF (cpass P Y lng) :=
  I1JIso.pendGF_pass hV Y.st lng hpf

/-- **`MInv` through the pass with any refusal that refuses the physically long records.** -/
theorem minv_cpass (hV : P.Valid) (hl : ∀ i, ¬ lng i → ¬ Weak.IsLongPhys P Y.st i)
    (h : MInv P (P.a Y.st.k) Y) :
    MInv P (P.b Y.st.k) (cpass P Y lng) ∧ I1RLRun.InterOK (cpass P Y lng) := by
  have hbb := bb_cpass P Y lng h.bb
  have hp2 := p2_cpass P Y lng h.book h.p2
  have hab : P.a Y.st.k < P.b Y.st.k := hV.a_mono (Nat.lt_succ_self _)
  refine ⟨⟨gf_cpass P Y.st lng hV h.gf, book_cpass P Y lng h.book, hbb, hp2, ?_, ?_, ?_, ?_,
    pendBk_cpass P Y lng h.book h.pendBk, pendGF_cpass P Y lng hV h.pendGF⟩, hp2, hbb⟩
  · rintro (j | i) p x α I0 hk
    · exact h.posCell j p x α I0 hk
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at hk
      injection hk with hp hx hα hI
      subst hx hI
      refine ⟨h.book.anchor i.1, fun c hc => ?_⟩
      obtain ⟨y, hy⟩ := Y.st.part.cell_nonempty c
      exact ⟨y, Finset.mem_inter.2 ⟨hy, Y.st.part.cell_subset_phys hc hy⟩⟩
  · rintro (j | i) p x α I0 hk
    · exact h.posIv j p x α I0 hk
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at hk
      injection hk with hp hx hα hI
      subst hI
      exact Y.st.part.phys_interval (h.book.ord i.1)
  · rintro (j | i) p x α I0 hk
    · exact h.posLen j p x α I0 hk
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at hk
      injection hk with hp hx hα hI
      subst hp hI
      have hs : ¬ lng i.1 := (Finset.mem_filter.1 i.2).2
      exact not_lt.1 (hl i.1 hs)
  · rintro (j | i) p x α I0 hk
    · exact (h.posGrade j p x α I0 hk).trans hab
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at hk
      injection hk with hp hx hα hI
      subst hp
      exact (WeakA.mem_selSet_of_mem_sel P (I1JNat.mem_short_sel P Y.st lng i.2)).2

end Main

/-- **LR3c** (the statement of `LRInv.minv_gpassF`). -/
theorem minv_gpassF' {P : Params} (hV : P.Valid) {Y : GState L} (h : MInv P (P.a Y.st.k) Y) :
    MInv P (P.b Y.st.k) (gpassF P Y) ∧ I1RLRun.InterOK (gpassF P Y) :=
  minv_cpass P Y (IsLongF P Y.st) hV (fun _ hi hp => hi (Or.inl hp)) h

end PX.LR
