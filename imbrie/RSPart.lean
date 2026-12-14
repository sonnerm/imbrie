import imbrie.RSDefs

/-! # RS · batch P: the partition of `Fin L` of a register (`RS_workorder.md`)

`partOf L cells` (`RSDefs`): cut points `0`, `L` and every `i` whose two neighbours `i - 1`, `i`
are not in one stored cell. Here: its cells are the clips of the stored cells that meet `Λ` and the
sites in no stored cell, for pairwise disjoint stored cells. Statements frozen; proofs open. -/

noncomputable section
open scoped Classical

namespace PX.RS

variable (L : ℕ) (cells : List PP.Iv)

theorem rsP_same_cell_gen (P : PX.Partition L) (i j : Fin L) (hij : i ≤ j) :
    P.cellOf i = P.cellOf j ↔ ∀ k, ¬ (i.val < P.cut k ∧ P.cut k ≤ j.val) := by
  constructor
  · intro h k hk
    have hi := P.mem_cellOf i
    have hj := P.mem_cellOf j
    rw [← h] at hj
    rw [PX.Partition.mem_cell] at hi hj
    have h1 : (P.cellOf i).castSucc < k := by
      by_contra hc
      have := P.mono.monotone (not_lt.1 hc)
      omega
    have h2 : (P.cellOf i).succ ≤ k := h1
    have := P.mono.monotone h2
    omega
  · intro h
    have hi := P.mem_cellOf i
    rw [PX.Partition.mem_cell] at hi
    have hj : j.val < P.cut (P.cellOf i).succ := by
      by_contra hc
      exact h _ ⟨hi.2, not_lt.1 hc⟩
    exact (P.cellOf_eq (PX.Partition.mem_cell P |>.2 ⟨by have : i.val ≤ j.val := hij; omega, hj⟩)).symm

theorem rsP_disj (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (d d' : PP.Iv)
    (hd1 : d ∈ cells) (hd2 : d' ∈ cells) (p : ℤ) (h1 : d.lo ≤ p) (h2 : p ≤ d.hi)
    (h3 : d'.lo ≤ p) (h4 : p ≤ d'.hi) : d = d' := by
  induction cells with
  | nil => simp at hd1
  | cons a l ih =>
    rw [List.pairwise_cons] at hd
    rcases List.mem_cons.1 hd1 with rfl | m1 <;> rcases List.mem_cons.1 hd2 with rfl | m2
    · rfl
    · exact absurd ⟨by omega, by omega⟩ (hd.1 _ m2)
    · exact absurd ⟨by omega, by omega⟩ (hd.1 _ m1)
    · exact ih hd.2 m1 m2

theorem rsP_mem_cut (m : ℕ) : m ∈ cutSet L cells ↔ ∃ k, (partOf L cells).cut k = m := by
  have := Finset.range_orderEmbOfFin (cutSet L cells) (cutSet_card L cells)
  constructor
  · intro h
    have h' : m ∈ (↑(cutSet L cells) : Set ℕ) := h
    rw [← this] at h'
    obtain ⟨k, hk⟩ := h'
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    have h' : m ∈ Set.range ((cutSet L cells).orderEmbOfFin (cutSet_card L cells)) := ⟨k, hk⟩
    rw [this] at h'
    exact h'

/-- P-1. Two sites lie in one cell of `partOf` iff no cut point lies strictly above the smaller and
at or below the larger. -/
theorem partOf_same_cell (i j : Fin L) (hij : i ≤ j) :
    (partOf L cells).cellOf i = (partOf L cells).cellOf j ↔
      ∀ m ∈ cutSet L cells, ¬ (i.val < m ∧ m ≤ j.val) := by
  rw [rsP_same_cell_gen L (partOf L cells) i j hij]
  constructor
  · intro h m hm
    obtain ⟨k, hk⟩ := (rsP_mem_cut L cells m).1 hm
    subst hk
    exact h k
  · intro h k
    exact h _ ((rsP_mem_cut L cells _).2 ⟨k, rfl⟩)

theorem rsP_cell_iff (P : PX.Partition L) (i j : Fin L) :
    j ∈ P.cell (P.cellOf i) ↔ P.cellOf j = P.cellOf i :=
  ⟨fun h => P.cellOf_eq h, fun h => by rw [← h]; exact P.mem_cellOf j⟩

theorem rsP_stored_up (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (d : PP.Iv)
    (hmem : d ∈ cells) (a b : Fin L) (hab : a ≤ b) (ha : a ∈ clip L d)
    (h : (partOf L cells).cellOf a = (partOf L cells).cellOf b) : b ∈ clip L d := by
  by_contra hb
  rw [mem_clip] at ha hb
  have hab' : a.val ≤ b.val := hab
  have hbL := b.isLt
  have hh := (partOf_same_cell L cells a b hab).1 h ((d.hi + 1).toNat) (by
    simp only [cutSet, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, Or.inr (Or.inr ?_)⟩
    rintro ⟨d', hd', h1, h2⟩
    have := rsP_disj cells hd d d' hmem hd' d.hi (by omega) le_rfl (by omega) (by omega)
    subst this
    omega)
  exact hh ⟨by omega, by omega⟩

theorem rsP_stored_down (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (d : PP.Iv)
    (hmem : d ∈ cells) (a b : Fin L) (hab : a ≤ b) (hb : b ∈ clip L d)
    (h : (partOf L cells).cellOf a = (partOf L cells).cellOf b) : a ∈ clip L d := by
  by_contra ha
  rw [mem_clip] at ha hb
  have hab' : a.val ≤ b.val := hab
  have hbL := b.isLt
  have hh := (partOf_same_cell L cells a b hab).1 h (d.lo.toNat) (by
    simp only [cutSet, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, Or.inr (Or.inr ?_)⟩
    rintro ⟨d', hd', h1, h2⟩
    have := rsP_disj cells hd d d' hmem hd' d.lo le_rfl (by omega) (by omega) (by omega)
    subst this
    omega)
  exact hh ⟨by omega, by omega⟩

/-- P-2. The cell of a site of a stored cell is the clip of that cell. -/
theorem partOf_stored (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (d : PP.Iv)
    (hmem : d ∈ cells) (i : Fin L) (hi : i ∈ clip L d) :
    (partOf L cells).cell ((partOf L cells).cellOf i) = clip L d := by
  ext j
  rw [rsP_cell_iff]
  constructor
  · intro h
    rcases le_total i j with hij | hij
    · exact rsP_stored_up L cells hd d hmem i j hij hi h.symm
    · exact rsP_stored_down L cells hd d hmem j i hij hi h
  · intro hj
    rcases le_total i j with hij | hij
    · exact ((partOf_same_cell L cells i j hij).2 (by
        intro m hm ⟨h1, h2⟩
        rw [mem_clip] at hi hj
        have hjL := j.isLt
        simp only [cutSet, Finset.mem_filter] at hm
        rcases hm.2 with h0 | h0 | h0
        · omega
        · omega
        · exact h0 ⟨d, hmem, by omega, by omega⟩)).symm
    · exact (partOf_same_cell L cells j i hij).2 (by
        intro m hm ⟨h1, h2⟩
        rw [mem_clip] at hi hj
        have hjL := i.isLt
        simp only [cutSet, Finset.mem_filter] at hm
        rcases hm.2 with h0 | h0 | h0
        · omega
        · omega
        · exact h0 ⟨d, hmem, by omega, by omega⟩)

/-- P-3. The cell of a site in no stored cell is that site. -/
theorem partOf_free (i : Fin L) (hi : ∀ d ∈ cells, i ∉ clip L d) :
    (partOf L cells).cell ((partOf L cells).cellOf i) = {i} := by
  ext j
  rw [rsP_cell_iff, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hne
    have hiL := i.isLt
    have hjL := j.isLt
    have hne' : i.val ≠ j.val := fun e => hne (Fin.ext e).symm
    rcases le_total i j with hij | hij
    · have := (partOf_same_cell L cells i j hij).1 h.symm (i.val + 1) (by
        simp only [cutSet, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, Or.inr (Or.inr ?_)⟩
        rintro ⟨d, hd, h1, h2⟩
        exact hi d hd (by rw [mem_clip]; omega))
      exact this ⟨by omega, by omega⟩
    · have := (partOf_same_cell L cells j i hij).1 h i.val (by
        simp only [cutSet, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, Or.inr (Or.inr ?_)⟩
        rintro ⟨d, hd, h1, h2⟩
        exact hi d hd (by rw [mem_clip]; omega))
      exact this ⟨by omega, by omega⟩
  · rintro rfl; rfl

/-- P-4. Every cell of `partOf` is flagged `part` and is the clip of a stored cell, or is flagged
singleton and is a site in no stored cell. -/
theorem partOf_cases (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (c : Fin (partOf L cells).n) :
    (flagOf L cells (partOf L cells) c = true ∧
        ∃ d ∈ cells, (partOf L cells).cell c = clip L d) ∨
    (flagOf L cells (partOf L cells) c = false ∧
        ∃ i, (partOf L cells).cell c = {i} ∧ ∀ d ∈ cells, i ∉ clip L d) := by
  obtain ⟨i, hi⟩ := (partOf L cells).cell_nonempty c
  have hc : (partOf L cells).cellOf i = c := (partOf L cells).cellOf_eq hi
  by_cases h : ∃ d ∈ cells, i ∈ clip L d
  · obtain ⟨d, hd', hid⟩ := h
    left
    have := partOf_stored L cells hd d hd' i hid
    rw [hc] at this
    refine ⟨?_, d, hd', this⟩
    simp only [flagOf, decide_eq_true_eq]
    exact ⟨d, hd', i, Finset.mem_inter.2 ⟨hi, hid⟩⟩
  · push Not at h
    right
    have := partOf_free L cells i h
    rw [hc] at this
    refine ⟨?_, i, this, h⟩
    simp only [flagOf, decide_eq_false_iff_not]
    rintro ⟨d, hd', ⟨x, hx⟩⟩
    rw [Finset.mem_inter, this, Finset.mem_singleton] at hx
    obtain ⟨rfl, hx2⟩ := hx
    exact h d hd' hx2

/-- P-5. With no stored cell, `partOf` has the cells of the singleton partition. -/
theorem partOf_nil (c : Fin (partOf L []).n) : ∃ i, (partOf L []).cell c = {i} := by
  rcases partOf_cases L [] List.Pairwise.nil c with ⟨-, d, hd, -⟩ | ⟨-, i, hi, -⟩
  · simp at hd
  · exact ⟨i, hi⟩

/-- P-6. Coarsening: if every stored cell of `cells` lies in a stored cell of `cells'`, a
partition whose cells are clips of `cells` or free sites refines `partOf L cells'`. -/
theorem partOf_refines (cells' : List PP.Iv)
    (hd' : cells'.Pairwise (fun c c' => ¬ c.Meets c'))
    (hsub : ∀ d ∈ cells, ∃ d' ∈ cells', d.Sub d') (Q : Partition L)
    (hQ : ∀ c : Fin Q.n, (∃ d ∈ cells, Q.cell c = clip L d) ∨ ∃ i, Q.cell c = {i}) :
    Q.Refines (partOf L cells') := by
  intro c
  obtain ⟨i, hi⟩ := Q.cell_nonempty c
  refine ⟨(partOf L cells').cellOf i, ?_⟩
  rcases hQ c with ⟨d, hd, hcd⟩ | ⟨j, hj⟩
  · obtain ⟨d', hd'', hs⟩ := hsub d hd
    rw [hcd] at hi ⊢
    rw [partOf_stored L cells' hd' d' hd'' i (clip_mono hs hi)]
    exact clip_mono hs
  · rw [hj] at hi ⊢
    rw [Finset.mem_singleton] at hi
    subst hi
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact (partOf L cells').mem_cellOf _

end PX.RS
