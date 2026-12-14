import imbrie.PXInvStrong

/-! # PX · two missing interface clauses: singleton flags (J1) and words with a pending seed (J3)

* `FlagOk s`: a new cell flagged singleton is one site, carries `T = 1`, and is an old cell
  flagged singleton. `IsStrong` leaves `StrongData.isPart` free, so the singleton clause of (J1)
  for `s.out` does not follow from it (`strong_j1` of the work order is false as frozen).
  `strong_j1'` proves (J1) from `FlagOk` (no `Clears`); `trivial_flagOk`.
* `SeedShape P I`: an ordinary record of the intermediate state whose word has a pending seed `R`
  is booked inside `B_R ∪ B_1 ∪ … ∪ B_m` with `|B_j| ≤ s q_j` and grade `p_R + Σ q_j`.
  `weak_seedShape`: the weak pass satisfies it, from the definition of words and T2(c) (taken as
  the hypothesis `hT2c`, the frozen statement of T2c). `strong_j3'`: (J3) for the output of any
  strong step (no `Clears`): with (S6), `|Σ′| ≤ 1 + Σ s q_j ≤ s (p_R + Σ q_j)` since `s p_R ≥ 1`. -/

noncomputable section
open scoped Classical
open Finset

namespace PX

open MBL Matrix ImbrieModel

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

/-- **(S2′) flags**: the interface clause that fixes `isPart` of the output. -/
def FlagOk {I : Inter L} (s : StrongData I) : Prop :=
  ∀ c', s.isPart c' = false → (s.part.cell c').card = 1 ∧ s.T c' = 1 ∧
    ∃ c, I.st.part.cell c = s.part.cell c' ∧ I.st.isPart c = false

theorem strong_j1' {I : Inter L} (s : StrongData I) (h1 : J1 I.st) (hs : IsStrong s)
    (hf : FlagOk s) : J1 s.out := by
  refine ⟨?_, ?_⟩
  · intro c'
    show MFI.SupportedOn (s.part.cell c') ((s.T c' * s.oldGates c' : unitaryGroup (Config L) ℂ) : Op L)
    have hm : ((s.T c' * s.oldGates c' : unitaryGroup (Config L) ℂ) : Op L) =
        (s.T c' : Op L) * (s.oldGates c' : Op L) := rfl
    rw [hm]
    refine IntervalAverage.SupportedOn.mul' (hs.T_supp c') ?_
    unfold StrongData.oldGates
    apply list_prod_supported
    intro V hV
    obtain ⟨c, hc1, rfl⟩ := List.mem_map.1 hV
    have hcc := (List.mem_filter.1 hc1).2
    have hcc' : I.st.part.cell c ⊆ s.part.cell c' := by simpa using hcc
    exact (h1.gate c).mono hcc'
  · intro c' hc'
    obtain ⟨hcard, hT, c0, hc0, hfl⟩ := hf c' hc'
    refine ⟨hcard, ?_⟩
    show s.T c' * s.oldGates c' = 1
    rw [hT, one_mul]
    unfold StrongData.oldGates
    apply List.prod_eq_one
    intro V hV
    obtain ⟨c, hc1, rfl⟩ := List.mem_map.1 hV
    have hcc := (List.mem_filter.1 hc1).2
    have hcc' : I.st.part.cell c ⊆ s.part.cell c' := by simpa using hcc
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard
    obtain ⟨x, hx⟩ := I.st.part.cell_nonempty c
    have hxa : x = a := by
      have := hcc' hx; rw [ha] at this; simpa using this
    have hc0a : I.st.part.cell c0 = {a} := hc0.trans ha
    have hcc0 : c = c0 := by
      by_contra hne
      have hd := I.st.part.cell_disjoint hne
      rw [Finset.disjoint_left] at hd
      exact hd hx (by rw [hc0a, hxa]; simp)
    subst hcc0
    exact (h1.single c hfl).2

theorem trivial_flagOk (I : Inter L) (h1 : J1 I.st) : FlagOk (trivialStep I) := by
  intro c' hc'
  obtain ⟨h, -⟩ := h1.single c' hc'
  exact ⟨h, rfl, c', rfl, hc'⟩

theorem acc_mem {L : ℕ} (P : Params) (X : State L) (x : Weak.AccIx P X) :
    x.1.1 ∈ Weak.short P X ∧ x.1.2 ∈ Weak.shells X x.1.1 := by
  have h := x.2
  unfold Weak.accSet at h
  obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.1 h
  obtain ⟨t, ht, h⟩ := Finset.mem_image.1 h
  have e1 : x.1.1 = i := by rw [← h]
  have e2 : x.1.2 = t := by rw [← h]
  rw [e1, e2]
  exact ⟨hi, (Finset.mem_filter.1 ht).1⟩

/-- **Shape of a word with a pending seed** (intermediate clause beside `InterWF.j3ord`). -/
def SeedShape (I : Inter L) : Prop :=
  ∀ i R, I.wordSeed i = some R → ∃ (m : ℕ) (B : Fin m → Finset (Fin I.st.part.n)) (q : Fin m → ℕ),
    (I.st.ord.entry i).book ⊆ (I.st.pend.entry R).base ∪ univ.biUnion B ∧
    (∀ j, (B j).card ≤ P.s * q j) ∧
    (I.st.ord.entry i).grade = (I.st.pend.entry R).grade + ∑ j, q j

theorem weak_seedShape (X : State L)
    (hT2c : ∀ i ∈ Weak.short P X, ∀ t ∈ Weak.shells X i,
      (Weak.tBook X i t).card ≤ P.s * Weak.tGrade P X i t) :
    SeedShape P (Weak.out P X) := by
  intro i R h
  rcases i with i | ⟨m, ⟨⟨⟨⟨i0, k⟩, hv⟩, f⟩, hm, hret⟩⟩
  · exact absurd h (by simp [Weak.out])
  · have hacc := fun x : Weak.AccIx P X => acc_mem P X x
    cases k
    · exact absurd h (by simp [Weak.out])
    · exact absurd h (by simp [Weak.out])
    · exact absurd h (by simp [Weak.out])
    all_goals
      simp only [Weak.out] at h
      cases h
      refine ⟨m, fun j => Weak.tBook X (f j).1.1 (f j).1.2,
        fun j => Weak.tGrade P X (f j).1.1 (f j).1.2, subset_rfl, ?_, rfl⟩
      intro j
      exact hT2c _ (hacc (f j)).1 _ (hacc (f j)).2

theorem strong_j3_pos_nc {I : Inter L} (s : StrongData I) (hI : InterWF P ω o I)
    (hs : IsStrong s) : ∀ j p x α I0, (s.out.atom j).kind = .pos p x α I0 →
    (s.out.atom j).book.card ≤ P.s * p := by
  rintro (j | τ) p x α I0 h
  · exact (I.st.part.card_rebook_le hs.coarsen _).trans (hI.j3pos j.1 p x α I0 h)
  · change AtomKind.table _ _ = AtomKind.pos p x α I0 at h
    cases h

theorem strong_j3' {I : Inter L} (s : StrongData I) (hP : P.Valid) (hI : InterWF P ω o I)
    (hs : IsStrong s) (hW : SeedShape P I) : J3 P s.out := by
  refine ⟨?_, ?_⟩
  · intro i
    show (I.st.part.rebook s.part (I.st.ord.entry i).book).card ≤ P.s * (I.st.ord.entry i).grade
    cases hi : I.wordSeed i with
    | none => exact (I.st.part.card_rebook_le hs.coarsen _).trans (hI.j3ord i hi)
    | some R =>
      obtain ⟨m, B, q, hb, hB, hg⟩ := hW i R hi
      obtain ⟨c', hc'⟩ := hs.seedBase i R hi
      have hsub : I.st.part.rebook s.part (I.st.ord.entry i).book ⊆
          {c'} ∪ univ.biUnion fun j => I.st.part.rebook s.part (B j) := by
        intro c'' hc''
        obtain ⟨c, hcb, hcs⟩ := (I.st.part.mem_rebook_iff hs.coarsen).1 hc''
        rcases Finset.mem_union.1 (hb hcb) with h | h
        · obtain ⟨x, hx⟩ := I.st.part.cell_nonempty c
          have h1 : x ∈ s.part.cell c' := hc' (I.st.part.cell_subset_phys h hx)
          have h2 : x ∈ s.part.cell c'' := hcs hx
          have : c' = c'' := by
            by_contra hne
            exact Finset.disjoint_left.1 (s.part.cell_disjoint hne) h1 h2
          simp [this]
        · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 h
          exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, mem_univ _,
            (I.st.part.mem_rebook_iff hs.coarsen).2 ⟨c, hj, hcs⟩⟩)
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hbu := Finset.card_biUnion_le (s := (univ : Finset (Fin m)))
        (t := fun j => I.st.part.rebook s.part (B j))
      have hj : ∀ j, (I.st.part.rebook s.part (B j)).card ≤ P.s * q j := fun j =>
        (I.st.part.card_rebook_le hs.coarsen _).trans (hB j)
      have hsum : ∑ j, (I.st.part.rebook s.part (B j)).card ≤ ∑ j, P.s * q j :=
        Finset.sum_le_sum fun j _ => hj j
      rw [← Finset.mul_sum] at hsum
      have hp := (hI.j0.pend R).2.1
      have h3 := hP.three_le_s
      rw [hg]
      have : 1 ≤ P.s * (I.st.pend.entry R).grade := Nat.mul_pos (by omega) hp
      rw [Nat.mul_add]
      simp only [Finset.card_singleton] at hcard
      omega
  · exact strong_j3_pos_nc P ω o s hI hs

end PX
