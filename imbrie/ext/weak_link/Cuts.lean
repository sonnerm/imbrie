import Mathlib

/-!
# Block decomposition of a chain determined by a set of cut bonds
-/

namespace WeakLink

open Classical in
/-- The composition whose boundaries are `0`, `L` and the sites `j + 1 < L` with `cut j`. -/
private noncomputable def cutsAsSet (L : ℕ) (cut : ℕ → Prop) : CompositionAsSet L where
  boundaries := Finset.univ.filter
    (fun x : Fin (L + 1) => x.val = 0 ∨ x.val = L ∨ ∃ j, x.val = j + 1 ∧ j + 1 < L ∧ cut j)
  zero_mem := by simp
  getLast_mem := by simp

private theorem mem_boundaries_iff {L : ℕ} (c : Composition L) (x : Fin (L + 1)) :
    x ∈ c.boundaries ↔ ∃ k, k ≤ c.length ∧ c.sizeUpTo k = x.val := by
  constructor
  · intro hx
    obtain ⟨k, -, hk⟩ := Finset.mem_map.1 hx
    refine ⟨k.val, Nat.lt_succ_iff.1 k.2, ?_⟩
    rw [← hk]
    rfl
  · rintro ⟨k, hk, hkx⟩
    refine Finset.mem_map.2 ⟨⟨k, Nat.lt_succ_iff.2 hk⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    exact hkx

private theorem no_between {L : ℕ} (c : Composition L) (i k : ℕ)
    (h1 : c.sizeUpTo i < c.sizeUpTo k) (h2 : c.sizeUpTo k < c.sizeUpTo (i + 1)) : False := by
  rcases le_or_gt k i with h | h
  · exact absurd (c.monotone_sizeUpTo h) (not_le.2 h1)
  · exact absurd (c.monotone_sizeUpTo (Nat.succ_le_of_lt h)) (not_le.2 h2)

private theorem of_boundaries {L : ℕ} (cut : ℕ → Prop) (c : Composition L)
    (hb : ∀ x : Fin (L + 1), x ∈ c.boundaries ↔
      (x.val = 0 ∨ x.val = L ∨ ∃ j, x.val = j + 1 ∧ j + 1 < L ∧ cut j)) :
    (∀ (j : ℕ) (h : j + 1 < L),
        c.index ⟨j, by omega⟩ ≠ c.index ⟨j + 1, h⟩ ↔ cut j) ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ →
        (∀ o : ℕ, o + ℓ < L → ∃ j, o ≤ j ∧ j < o + ℓ ∧ cut j) →
        ∀ i : Fin c.length, c.blocksFun i ≤ ℓ := by
  -- a cut bond `j` gives a boundary at `j + 1`
  have hcut : ∀ j, j + 1 < L → cut j → ∃ k, c.sizeUpTo k = j + 1 := by
    intro j hj hc
    have hmem : (⟨j + 1, by omega⟩ : Fin (L + 1)) ∈ c.boundaries :=
      (hb _).2 (Or.inr (Or.inr ⟨j, rfl, hj, hc⟩))
    obtain ⟨k, -, hk⟩ := (mem_boundaries_iff c _).1 hmem
    exact ⟨k, hk⟩
  refine ⟨?_, ?_⟩
  · intro j h
    have hjL : j < L := by omega
    have ha1 := c.sizeUpTo_index_le ⟨j, hjL⟩
    have ha2 := c.lt_sizeUpTo_index_succ ⟨j, hjL⟩
    simp only [Fin.val_succ] at ha1 ha2
    constructor
    · intro hne
      have hlt : ¬ j + 1 < c.sizeUpTo ((c.index ⟨j, hjL⟩ : ℕ) + 1) := by
        intro hlt
        apply hne
        apply c.mem_range_embedding_iff'.1
        rw [c.mem_range_embedding_iff]
        exact ⟨by simp only; omega, hlt⟩
      have heq : c.sizeUpTo ((c.index ⟨j, hjL⟩ : ℕ) + 1) = j + 1 := by omega
      have hmem : (⟨j + 1, by omega⟩ : Fin (L + 1)) ∈ c.boundaries :=
        (mem_boundaries_iff c _).2 ⟨_, Nat.succ_le_of_lt (c.index ⟨j, hjL⟩).2, heq⟩
      rcases (hb _).1 hmem with h0 | h0 | ⟨j', hj', -, hc⟩
      · simp at h0
      · simp only at h0
        omega
      · simp only at hj'
        have : j = j' := by omega
        rwa [this]
    · intro hc heq
      obtain ⟨k, hk⟩ := hcut j h hc
      have hb2 := c.lt_sizeUpTo_index_succ ⟨j + 1, h⟩
      rw [← heq] at hb2
      simp only [Fin.val_succ] at hb2
      exact no_between c (c.index ⟨j, hjL⟩) k (by omega) (by omega)
  · intro ℓ _ hwin i
    by_contra hgt
    rw [not_le] at hgt
    have hsucc := c.sizeUpTo_succ' i
    have hle := c.sizeUpTo_le ((i : ℕ) + 1)
    obtain ⟨j, hj1, hj2, hc⟩ := hwin (c.sizeUpTo i) (by omega)
    obtain ⟨k, hk⟩ := hcut j (by omega) hc
    exact no_between c i k (by omega) (by omega)

/-- A set of cut bonds determines a decomposition of the chain into blocks: two
neighbouring sites `j, j+1` lie in different blocks exactly when the bond `j` is cut.
If every window of `ℓ` consecutive bonds contains a cut, all blocks have length at most `ℓ`. -/
theorem exists_composition_of_cuts (L : ℕ) (cut : ℕ → Prop) :
    ∃ c : Composition L,
      (∀ (j : ℕ) (h : j + 1 < L),
        c.index ⟨j, by omega⟩ ≠ c.index ⟨j + 1, h⟩ ↔ cut j) ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ →
        (∀ o : ℕ, o + ℓ < L → ∃ j, o ≤ j ∧ j < o + ℓ ∧ cut j) →
        ∀ i : Fin c.length, c.blocksFun i ≤ ℓ := by
  refine ⟨(cutsAsSet L cut).toComposition, of_boundaries cut _ ?_⟩
  intro x
  rw [CompositionAsSet.toComposition_boundaries]
  simp [cutsAsSet]

end WeakLink