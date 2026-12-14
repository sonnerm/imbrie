import Mathlib.Data.Finset.Card

/-! # QRYCDistRank · Y1 leaf L4a: ranks inside groups (pure combinatorics)

Log: `QR_YC_log.md` §L4. New file. -/

set_option autoImplicit false

open scoped Classical

namespace QRYCDist.Rank

variable {ι β : Type*} [Fintype ι]

/-- The rank of `v` in its group: the number of group members with smaller key. -/
noncomputable def rank (g : ι → β) (e : ι → ℤ) (v : ι) : ℕ :=
  (Finset.univ.filter fun w => g w = g v ∧ e w < e v).card

variable {g : ι → β} {e : ι → ℤ}

theorem rank_lt {v k : ι} (hg : g v = g k)
    (hlt : e v < e k) : rank g e v < rank g e k := by
  unfold rank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨v, ?_, ?_⟩
    · simp [hg, hlt]
    · simp
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨hw.1.trans hg, hw.2.trans hlt⟩

theorem lt_of_rank_lt (hinj : ∀ v w, g v = g w → e v = e w → v = w) {v k : ι} (hg : g v = g k)
    (h : rank g e v < rank g e k) : e v < e k := by
  by_contra hn
  push Not at hn
  rcases hn.lt_or_eq with h1 | h1
  · exact absurd (rank_lt hg.symm h1) (by omega)
  · have := hinj k v hg.symm h1
    subst this
    omega

theorem rank_inj (hinj : ∀ v w, g v = g w → e v = e w → v = w) {v w : ι} (hg : g v = g w)
    (h : rank g e v = rank g e w) : v = w := by
  rcases lt_trichotomy (e v) (e w) with h1 | h1 | h1
  · exact absurd (rank_lt hg h1) (by omega)
  · exact hinj v w hg h1
  · exact absurd (rank_lt hg.symm h1) (by omega)

/-- The members of the group strictly between `v` and `k` in rank are those strictly between in key. -/
theorem mid_eq (hinj : ∀ v w, g v = g w → e v = e w → v = w) {v k : ι} (hg : g v = g k) :
    (Finset.univ.filter fun l => g l = g v ∧ rank g e v < rank g e l ∧ rank g e l < rank g e k) =
      Finset.univ.filter fun l => g l = g v ∧ e v < e l ∧ e l < e k := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, lt_of_rank_lt hinj h0.symm h1, lt_of_rank_lt hinj (h0.trans hg) h2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, rank_lt h0.symm h1, rank_lt (h0.trans hg) h2⟩

theorem mid_card (hinj : ∀ v w, g v = g w → e v = e w → v = w) {v k : ι} (hg : g v = g k)
    (hlt : e v < e k) :
    (Finset.univ.filter fun l => g l = g v ∧ rank g e v < rank g e l ∧ rank g e l < rank g e k).card + 1 =
      rank g e k - rank g e v := by
  rw [mid_eq hinj hg]
  have hr := rank_lt hg hlt
  have hU : (Finset.univ.filter fun l => g l = g v ∧ e v < e l ∧ e l < e k) ∪
      insert v (Finset.univ.filter fun w => g w = g v ∧ e w < e v) =
      Finset.univ.filter fun w => g w = g k ∧ e w < e k := by
    ext w
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h0, h1, h2⟩ | rfl | ⟨h0, h1⟩)
      · exact ⟨h0.trans hg, h2⟩
      · exact ⟨hg, hlt⟩
      · exact ⟨h0.trans hg, h1.trans hlt⟩
    · rintro ⟨h0, h1⟩
      have h0' : g w = g v := h0.trans hg.symm
      rcases lt_trichotomy (e w) (e v) with h2 | h2 | h2
      · exact Or.inr (Or.inr ⟨h0', h2⟩)
      · exact Or.inr (Or.inl (hinj w v h0' h2))
      · exact Or.inl ⟨h0', h2, h1⟩
  have hD : Disjoint (Finset.univ.filter fun l => g l = g v ∧ e v < e l ∧ e l < e k)
      (insert v (Finset.univ.filter fun w => g w = g v ∧ e w < e v)) := by
    rw [Finset.disjoint_left]
    intro l hl hl'
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hl hl'
    rcases hl' with rfl | h
    · exact lt_irrefl _ hl.2.1
    · exact absurd h.2 (not_lt.mpr hl.2.1.le)
  have hc := congrArg Finset.card hU
  rw [Finset.card_union_of_disjoint hD, Finset.card_insert_of_notMem (by simp)] at hc
  unfold rank at hr ⊢
  omega

end QRYCDist.Rank
