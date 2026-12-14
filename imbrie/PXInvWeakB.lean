import imbrie.PXInvWeakA
import imbrie.PXShellA
import imbrie.PXShellB

/-! # PX · weak pass invariants, part B: (J2), (J3) for words without a pending seed, (J5). -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open Finset

namespace PX

open MBL ImbrieModel

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

namespace WeakB

/-! ### Support algebra -/

theorem supp_comm {S T : Finset (Fin L)} {A B : Op L} (hA : MFI.SupportedOn S A)
    (hB : MFI.SupportedOn T B) : MFI.SupportedOn (S ∪ T) (comm A B) := by
  intro j hj Q
  have hjS : j ∉ S := fun h => hj (Finset.mem_union_left _ h)
  have hjT : j ∉ T := fun h => hj (Finset.mem_union_right _ h)
  unfold comm
  exact ((hA j hjS Q).mul_right (hB j hjT Q)).sub_right ((hB j hjT Q).mul_right (hA j hjS Q))

theorem supp_smul {S : Finset (Fin L)} {A : Op L} (c : ℂ) (hA : MFI.SupportedOn S A) :
    MFI.SupportedOn S (c • A) := fun j hj Q => (hA j hj Q).smul_right c

theorem commute_comm {a A B : Op L} (hA : Commute a A) (hB : Commute a B) : Commute a (comm A B) := by
  unfold comm
  exact (hA.mul_right hB).sub_right (hB.mul_right hA)

theorem commute_diag {a b : Op L} (ha : a.IsDiag) (hb : b.IsDiag) : Commute a b := by
  rw [← ha.diagonal_diag, ← hb.diagonal_diag]
  show Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  exact mul_comm _ _

theorem pinch_isDiag (A : Op L) : (pinch A).IsDiag := by
  unfold pinch; exact Matrix.isDiag_diagonal _

section WF
variable {X : State L}

theorem acc_facts (x : Weak.AccIx P X) :
    x.1.1 ∈ Weak.short P X ∧ x.1.2 ∈ Weak.shells X x.1.1 := by
  have h := x.2
  unfold Weak.accSet at h
  obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.1 h
  obtain ⟨t, ht, h⟩ := Finset.mem_image.1 h
  have e1 : x.1.1 = i := by rw [← h]
  have e2 : x.1.2 = t := by rw [← h]
  rw [e1, e2]
  exact ⟨hi, (Finset.mem_filter.1 ht).1⟩

theorem book_sub_base (i : X.ord.idx) : (X.ord.entry i).book ⊆ Weak.base X i := by
  intro c hc
  unfold Weak.base Weak.layer
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hc)

theorem base_booking (hP : P.Valid) (hX : WellFormed P ω o X) {i : X.ord.idx}
    (hi : i ∈ Weak.sel P X) : X.part.IsBooking (Weak.base X i) :=
  (WeakA.layer_booking P ω o hP hX hi (WeakA.layer_booking P ω o hP hX hi (hX.j2.ord i).2.2).1).1

theorem sel_short_or_long {i : X.ord.idx} (hi : i ∈ Weak.sel P X) :
    i ∈ Weak.short P X ∨ i ∈ Weak.long P X := by
  by_cases h : Weak.IsLong P X i
  · exact Or.inr (Finset.mem_filter.2 ⟨hi, h⟩)
  · exact Or.inl (Finset.mem_filter.2 ⟨hi, h⟩)

theorem R_of_long {i : X.ord.idx} (h : Weak.IsLong P X i) : Weak.R P X i = (X.ord.entry i).op := by
  unfold Weak.R; simp only [h, ↓reduceIte]

theorem R_of_short {i : X.ord.idx} (h : i ∈ Weak.short P X) :
    Weak.R P X i = Weak.goff X i + comm (∑ t ∈ Weak.acc P X i,
      ((Weak.cap P X i t : ℝ) : ℂ) • Weak.A P X i t) X.D := by
  unfold Weak.R; simp only [WeakA.not_long_of_short P h, ↓reduceIte]; rfl

variable {P ω o}

theorem R_supp (hP : P.Valid) (hX : WellFormed P ω o X) {i : X.ord.idx} (hi : i ∈ Weak.sel P X) :
    MFI.SupportedOn (X.part.phys (Weak.base X i)) (Weak.R P X i) := by
  rcases sel_short_or_long P hi with h | h
  · rw [R_of_short P h]
    exact T2d_supp P ω o hP hX h (fun t => Weak.cap P X i t) (Weak.acc P X i)
      (Finset.filter_subset _ _)
  · rw [R_of_long P (Finset.mem_filter.1 h).2]
    exact ((hX.j2.ord i).1).mono (X.part.phys_mono (book_sub_base i))

theorem commute_gd (hX : WellFormed P ω o X) (j : X.aIdx) (i : X.ord.idx) :
    Commute (X.atom j).op (Weak.gd X i) :=
  commute_diag (hX.j9.diag j) (pinch_isDiag _)

theorem R_comm (hP : P.Valid) (hX : WellFormed P ω o X) {i : X.ord.idx} (hi : i ∈ Weak.sel P X)
    (j : X.aIdx) (src : Fin L ⊕ Fin (L + 1)) (hj : (X.atom j).kind = .bare src)
    (hout : ¬ bareSites src ⊆ X.part.phys (Weak.base X i)) :
    Commute (X.atom j).op (Weak.R P X i) := by
  rcases sel_short_or_long P hi with h | h
  · rw [R_of_short P h]
    exact T2d_buffer P ω o hP hX h (fun t => Weak.cap P X i t) (Weak.acc P X i)
      (Finset.filter_subset _ _) j src hj hout
  · rw [R_of_long P (Finset.mem_filter.1 h).2]
    exact hX.j5.ord j src i hj (fun hs => hout (hs.trans (X.part.phys_mono (book_sub_base i))))

theorem Ahat_supp (hP : P.Valid) (hX : WellFormed P ω o X) (x : Weak.AccIx P X) :
    MFI.SupportedOn (X.part.phys (Weak.tBook X x.1.1 x.1.2)) (Weak.Ahat P X x.1.1 x.1.2) := by
  obtain ⟨hi, ht⟩ := acc_facts P x
  exact supp_smul _ (T2b_supp P ω o hP hX hi ht)

theorem Ahat_comm (hP : P.Valid) (hX : WellFormed P ω o X) (x : Weak.AccIx P X) (j : X.aIdx)
    (src : Fin L ⊕ Fin (L + 1)) (hj : (X.atom j).kind = .bare src)
    (hout : ¬ bareSites src ⊆ X.part.phys (Weak.tBook X x.1.1 x.1.2)) :
    Commute (X.atom j).op (Weak.Ahat P X x.1.1 x.1.2) := by
  obtain ⟨hi, ht⟩ := acc_facts P x
  exact (T2b_buffer P ω o hP hX hi ht j src hj hout).smul_right _

theorem tBook_facts (hP : P.Valid) (hX : WellFormed P ω o X) (x : Weak.AccIx P X) :
    X.part.IsBooking (Weak.tBook X x.1.1 x.1.2) ∧
      (Weak.tBook X x.1.1 x.1.2).card ≤ P.s * Weak.tGrade P X x.1.1 x.1.2 := by
  obtain ⟨hi, ht⟩ := acc_facts P x
  exact T2c P ω o hP hX hi ht

/-! ### Seeds -/

theorem sBook_booking (hP : P.Valid) (hX : WellFormed P ω o X) (s : Weak.Seed P X) :
    X.part.IsBooking (Weak.sBook P X s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ <;> simp only [Weak.ValidSeed] at hv <;> simp only [Weak.sBook]
  · exact (hX.j2.ord i).2.2
  · exact (hX.j2.ord i).2.2
  · exact (hX.j2.ord i).2.2
  · exact base_booking P ω o hP hX (WeakA.mem_short_sel P hv.1)
  · exact base_booking P ω o hP hX (Finset.mem_filter.1 hv.1).1

theorem sBook_anchor (hX : WellFormed P ω o X) (s : Weak.Seed P X) :
    (X.ord.entry s.1.1).anchor ∈ X.part.phys (Weak.sBook P X s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  have h := (hX.j2.ord i).2.1
  cases κ <;> simp only [Weak.sBook]
  · exact h
  · exact h
  · exact h
  · exact X.part.phys_mono (book_sub_base i) h
  · exact X.part.phys_mono (book_sub_base i) h

theorem sBook_card (hX : WellFormed P ω o X) (s : Weak.Seed P X) (h1 : s.1.2 ≠ .res)
    (h2 : s.1.2 ≠ .long) : (Weak.sBook P X s).card ≤ P.s * (X.ord.entry s.1.1).grade := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ <;> simp only [Weak.sBook] at h1 h2 ⊢
  · exact hX.j3.ord i
  · exact hX.j3.ord i
  · exact hX.j3.ord i
  · exact absurd rfl h1
  · exact absurd rfl h2

theorem sOp_supp (hP : P.Valid) (hX : WellFormed P ω o X) (s : Weak.Seed P X) :
    MFI.SupportedOn (X.part.phys (Weak.sBook P X s)) (Weak.sOp P X s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  simp only [Weak.ValidSeed] at hv
  cases κ <;> simp only [Weak.sBook, Weak.sOp]
  · exact (hX.j2.ord i).1
  · exact CrowdedRun.diagonal_supported (hX.j2.ord i).1
  · exact goff_supp P ω o hX i
  · exact R_supp hP hX (WeakA.mem_short_sel P hv.1)
  · exact ((hX.j2.ord i).1).mono (X.part.phys_mono (book_sub_base i))

theorem sOp_comm (hP : P.Valid) (hX : WellFormed P ω o X) (s : Weak.Seed P X) (j : X.aIdx)
    (src : Fin L ⊕ Fin (L + 1)) (hj : (X.atom j).kind = .bare src)
    (hout : ¬ bareSites src ⊆ X.part.phys (Weak.sBook P X s)) :
    Commute (X.atom j).op (Weak.sOp P X s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  simp only [Weak.ValidSeed] at hv
  cases κ <;> simp only [Weak.sBook, Weak.sOp] at hout ⊢
  · exact hX.j5.ord j src i hj hout
  · exact commute_gd hX j i
  · exact (hX.j5.ord j src i hj hout).sub_right (commute_gd hX j i)
  · exact R_comm hP hX (WeakA.mem_short_sel P hv.1) j src hj hout
  · exact hX.j5.ord j src i hj
      (fun hs => hout (hs.trans (X.part.phys_mono (book_sub_base i))))

/-! ### Nested commutators -/

/-- the retention rule from a base booking `K`. -/
def RetK (K : Finset (Fin X.part.n)) {m : ℕ} (w : Fin m → Weak.AccIx P X) : Prop :=
  ∀ i : Fin m, (Weak.tBook X (w i).1.1 (w i).1.2 ∩
    (K ∪ (univ.filter fun j : Fin m => j < i).biUnion
      fun j => Weak.tBook X (w j).1.1 (w j).1.2)).Nonempty

theorem retK_tail {K : Finset (Fin X.part.n)} {m : ℕ} (w : Fin (m + 1) → Weak.AccIx P X)
    (h : RetK (P := P) K w) :
    RetK (P := P) (K ∪ Weak.tBook X (w 0).1.1 (w 0).1.2) (fun i : Fin m => w i.succ) := by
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

theorem retK_zero {K : Finset (Fin X.part.n)} {m : ℕ} (w : Fin (m + 1) → Weak.AccIx P X)
    (h : RetK (P := P) K w) : (Weak.tBook X (w 0).1.1 (w 0).1.2 ∩ K).Nonempty := by
  obtain ⟨y, hy⟩ := h 0
  refine ⟨y, ?_⟩
  rw [Finset.mem_inter] at hy ⊢
  refine ⟨hy.1, ?_⟩
  rcases Finset.mem_union.1 hy.2 with h1 | h1
  · exact h1
  · obtain ⟨j, hj, _⟩ := Finset.mem_biUnion.1 h1
    exact absurd (Finset.mem_filter.1 hj).2 (Fin.not_lt_zero _)

theorem nest_cons {m : ℕ} (F₀ : Op L) (w : Fin (m + 1) → Weak.AccIx P X) :
    Weak.nest P X F₀ w =
      Weak.nest P X (comm (Weak.Ahat P X (w 0).1.1 (w 0).1.2) F₀) (fun i : Fin m => w i.succ) := by
  unfold Weak.nest
  rw [List.ofFn_succ]
  rfl

theorem union_cons {K : Finset (Fin X.part.n)} {m : ℕ} (w : Fin (m + 1) → Weak.AccIx P X) :
    K ∪ univ.biUnion (fun i => Weak.tBook X (w i).1.1 (w i).1.2) =
      (K ∪ Weak.tBook X (w 0).1.1 (w 0).1.2) ∪
        univ.biUnion (fun i : Fin m => Weak.tBook X (w i.succ).1.1 (w i.succ).1.2) := by
  ext y
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ]
  tauto

variable (P ω o)

theorem nest_supp (hP : P.Valid) (hX : WellFormed P ω o X) :
    ∀ (m : ℕ) (w : Fin m → Weak.AccIx P X) (K : Finset (Fin X.part.n)) (F₀ : Op L),
      X.part.IsBooking K → MFI.SupportedOn (X.part.phys K) F₀ → RetK (P := P) K w →
      X.part.IsBooking (K ∪ univ.biUnion fun i => Weak.tBook X (w i).1.1 (w i).1.2) ∧
      MFI.SupportedOn (X.part.phys (K ∪ univ.biUnion fun i => Weak.tBook X (w i).1.1 (w i).1.2))
        (Weak.nest P X F₀ w) := by
  intro m
  induction m with
  | zero =>
    intro w K F₀ hK hF _
    simp only [Finset.univ_eq_empty, Finset.biUnion_empty, Finset.union_empty]
    exact ⟨hK, hF⟩
  | succ m ih =>
    intro w K F₀ hK hF hR
    have h0 := retK_zero w hR
    have hb0 := tBook_facts hP hX (w 0)
    set K' := K ∪ Weak.tBook X (w 0).1.1 (w 0).1.2 with hK'
    have hK'b : X.part.IsBooking K' :=
      ⟨hK.1.mono Finset.subset_union_left,
        by rw [hK', Finset.union_comm]; exact ival_union hb0.1.2 hK.2 h0⟩
    have hF' : MFI.SupportedOn (X.part.phys K')
        (comm (Weak.Ahat P X (w 0).1.1 (w 0).1.2) F₀) := by
      have := supp_comm (Ahat_supp hP hX (w 0)) hF
      rw [← X.part.phys_union, Finset.union_comm] at this
      exact this
    have := ih (fun i : Fin m => w i.succ) K' _ hK'b hF' (retK_tail w hR)
    rw [union_cons, nest_cons]
    exact this

theorem nest_comm (hP : P.Valid) (hX : WellFormed P ω o X) (j : X.aIdx)
    (src : Fin L ⊕ Fin (L + 1)) (hj : (X.atom j).kind = .bare src) {m : ℕ}
    (w : Fin m → Weak.AccIx P X)
    (hout : ∀ i, ¬ bareSites src ⊆ X.part.phys (Weak.tBook X (w i).1.1 (w i).1.2))
    (F₀ : Op L) (hF : Commute (X.atom j).op F₀) :
    Commute (X.atom j).op (Weak.nest P X F₀ w) := by
  unfold Weak.nest
  have key : ∀ (l : List (Weak.AccIx P X)),
      (∀ x ∈ l, ¬ bareSites src ⊆ X.part.phys (Weak.tBook X x.1.1 x.1.2)) →
      ∀ F : Op L, Commute (X.atom j).op F →
      Commute (X.atom j).op (l.foldl (fun Y t => comm (Weak.Ahat P X t.1.1 t.1.2) Y) F) := by
    intro l
    induction l with
    | nil => intro _ F hF; exact hF
    | cons t l ih =>
      intro hl F hF
      exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _
        (commute_comm (Ahat_comm hP hX t j src hj (hl t List.mem_cons_self)) hF)
  refine key _ ?_ F₀ hF
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  exact hout i

end WF

end WeakB

section T1W
variable {X : State L} (hP : P.Valid) (hω : AJGood.UnitBox ω) (hX : WellFormed P ω o X)
  (hG : X.GradedFinite) (hQ : X.NoPending)
include hP hω hX hG hQ

theorem weak_j2 : J2 (Weak.out P X).st := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | w)
    · exact hX.j2.ord i.1
    · have hn := WeakB.nest_supp P ω o hP hX w.1 w.2.1.2 (Weak.sBook P X w.2.1.1)
        (Weak.sOp P X w.2.1.1) (WeakB.sBook_booking hP hX _) (WeakB.sOp_supp hP hX _) w.2.2.2
      refine ⟨?_, ?_, hn.1⟩
      · exact WeakB.supp_smul _ hn.2
      · exact X.part.phys_mono Finset.subset_union_left (WeakB.sBook_anchor hX _)
  · rintro (q | ⟨i, hi⟩)
    · exact (hQ.false q).elim
    · have hsel := (Finset.mem_filter.1 hi).1
      exact ⟨WeakB.R_supp hP hX hsel,
        (hX.j2.ord i).2.1,
        (hX.j2.ord i).2.2, WeakB.base_booking P ω o hP hX hsel⟩
  · rintro (j | ⟨i, hi⟩) p x α I0 hk
    · exact hX.j2.pos j p x α I0 hk
    · have hk' : (⟨Weak.gd X i, .pos (X.ord.entry i).grade (X.ord.entry i).anchor
          (X.ord.entry i).weight (X.part.phys (X.ord.entry i).book), (X.ord.entry i).book⟩ :
          Atom L X.part.n).kind = .pos p x α I0 := hk
      simp only [AtomKind.pos.injEq] at hk'
      obtain ⟨-, rfl, -, rfl⟩ := hk'
      have h2 := hX.j2.ord i
      refine ⟨CrowdedRun.diagonal_supported h2.1, h2.2.1, h2.2.2, h2.2.1, ?_⟩
      intro c hc
      obtain ⟨y, hy⟩ := X.part.cell_nonempty c
      exact ⟨y, Finset.mem_inter.2 ⟨hy, X.part.cell_subset_phys hc hy⟩⟩

theorem weak_j3ord : ∀ i, (Weak.out P X).wordSeed i = none →
    ((Weak.out P X).st.ord.entry i).book.card ≤ P.s * ((Weak.out P X).st.ord.entry i).grade := by
  rintro (i | w) hw
  · exact hX.j3.ord i.1
  · have hk : w.2.1.1.1.2 ≠ .res ∧ w.2.1.1.1.2 ≠ .long := by
      change (match h : w.2.1.1.1.2 with
        | Weak.SeedKind.res => some _
        | Weak.SeedKind.long => some _
        | _ => none) = none at hw
      split at hw
      · exact absurd hw (by simp)
      · exact absurd hw (by simp)
      · rename_i h1 h2
        exact ⟨fun h => h1 h, fun h => h2 h⟩
    have hs := WeakB.sBook_card hX w.2.1.1 hk.1 hk.2
    show (Weak.wBook P X w).card ≤ P.s * Weak.wGrade P X w
    unfold Weak.wBook Weak.wGrade
    calc _ ≤ (Weak.sBook P X w.2.1.1).card + (univ.biUnion fun i => Weak.tBook X (w.2.1.2 i).1.1
            (w.2.1.2 i).1.2).card := Finset.card_union_le _ _
      _ ≤ (Weak.sBook P X w.2.1.1).card + ∑ i, (Weak.tBook X (w.2.1.2 i).1.1
            (w.2.1.2 i).1.2).card := Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ P.s * (X.ord.entry w.2.1.1.1.1).grade + ∑ i, P.s * Weak.tGrade P X (w.2.1.2 i).1.1
            (w.2.1.2 i).1.2 :=
          Nat.add_le_add hs (Finset.sum_le_sum fun i _ => (WeakB.tBook_facts hP hX _).2)
      _ = _ := by rw [← Finset.mul_sum, mul_add]

theorem weak_j5 : J5 (Weak.out P X).st := by
  refine ⟨?_, ?_⟩
  · rintro (j | j) src (i | w) hj hout
    · exact hX.j5.ord j src i.1 hj hout
    · have hj' : (X.atom j).kind = .bare src := hj
      have hout' : ¬ bareSites src ⊆ X.part.phys (Weak.wBook P X w) := hout
      have hs : ¬ bareSites src ⊆ X.part.phys (Weak.sBook P X w.2.1.1) := fun h =>
        hout' (h.trans (X.part.phys_mono Finset.subset_union_left))
      have hc := WeakB.nest_comm P ω o hP hX j src hj' w.2.1.2 (fun i h => hout'
        (h.trans (X.part.phys_mono (fun y hy => Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hy⟩))))) _
        (WeakB.sOp_comm hP hX w.2.1.1 j src hj' hs)
      exact hc.smul_right _
    · exact absurd hj (by intro h; cases h)
    · exact absurd hj (by intro h; cases h)
  · rintro (j | j) src (q | ⟨i, hi⟩) hj hout
    · exact (hQ.false q).elim
    · exact WeakB.R_comm hP hX (Finset.mem_filter.1 hi).1 j src hj hout
    · exact absurd hj (by intro h; cases h)
    · exact absurd hj (by intro h; cases h)

end T1W

end PX
