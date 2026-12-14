import imbrie.ext.Definitions

open MBL

namespace HeavyTail

/-- An operator fixed by `localize T` vanishes between configurations differing off `T`. -/
private lemma localized_apply_eq_zero {L : ℕ} {T : Finset (Fin L)} {A : Op L}
    (hA : localize T A = A) {s t : Config L} {j : Fin L} (hj : j ∉ T) (hne : s j ≠ t j) :
    A s t = 0 := by
  rw [← congrFun (congrFun hA s) t]
  unfold localize
  simp only [Matrix.of_apply]
  split_ifs with h
  · exact absurd (h j hj) hne
  · rfl

/-- The entries of an operator fixed by `localize T`, between configurations agreeing off
`T`, depend only on the restrictions of the two configurations to `T`. -/
private lemma localized_apply_congr {L : ℕ} {T : Finset (Fin L)} {A : Op L}
    (hA : localize T A = A) {s t s' t' : Config L}
    (hs : ∀ j ∈ T, s j = s' j) (ht : ∀ j ∈ T, t j = t' j)
    (hst : ∀ j, j ∉ T → s j = t j) (hst' : ∀ j, j ∉ T → s' j = t' j) :
    A s t = A s' t' := by
  have key : ∀ u v : Config L, (∀ j, j ∉ T → u j = v j) →
      A u v = (2 : ℂ)⁻¹ ^ L * ∑ w : Config L, A (splice T u w) (splice T v w) := by
    intro u v huv
    rw [← congrFun (congrFun hA u) v]
    unfold localize
    simp only [Matrix.of_apply]
    split_ifs
    rfl
  have hsp : ∀ u u' : Config L, (∀ j ∈ T, u j = u' j) → splice T u = splice T u' := by
    intro u u' h
    funext w j
    unfold splice
    split_ifs with hj
    · exact h j hj
    · rfl
  rw [key s t hst, key s' t' hst', hsp s s' hs, hsp t t' ht]

/-- The product of two localized operators, diagonal on the overlap of their supports, has
a single nonzero term in each entry. -/
private lemma mul_apply_of_localized {L : ℕ} (T S : Finset (Fin L)) (A B : Op L)
    (hA : localize T A = A) (hB : localize S B = B)
    (hAd : ∀ j ∈ T, j ∈ S → ∀ s t : Config L, s j ≠ t j → A s t = 0)
    (s t : Config L) :
    (A * B) s t = A s (fun j => if j ∈ T ∧ j ∉ S then t j else s j) *
      B (fun j => if j ∈ T ∧ j ∉ S then t j else s j) t := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single _ ?_ ?_
  · intro w _ hw
    by_contra hne
    obtain ⟨hAne, hBne⟩ := mul_ne_zero_iff.mp hne
    apply hw
    funext j
    by_cases hT : j ∈ T
    · by_cases hS : j ∈ S
      · simp only [hT, hS, not_true_eq_false, and_false, ↓reduceIte]
        by_contra h
        exact hAne (hAd j hT hS s w (Ne.symm h))
      · simp only [hT, hS, not_false_eq_true, and_self, ↓reduceIte]
        by_contra h
        exact hBne (localized_apply_eq_zero hB hS h)
    · simp only [hT, false_and, ↓reduceIte]
      by_contra h
      exact hAne (localized_apply_eq_zero hA hT (Ne.symm h))
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Two operators fixed by the conditional expectations onto `T` and `S`, both diagonal at
every site of `T ∩ S`, commute. -/
theorem commute_of_localized {L : ℕ} (T S : Finset (Fin L)) (A B : Op L)
    (hA : localize T A = A) (hB : localize S B = B)
    (hAd : ∀ j ∈ T, j ∈ S → ∀ s t : Config L, s j ≠ t j → A s t = 0)
    (hBd : ∀ j ∈ T, j ∈ S → ∀ s t : Config L, s j ≠ t j → B s t = 0) :
    Commute A B := by
  show A * B = B * A
  ext s t
  rw [mul_apply_of_localized T S A B hA hB hAd s t,
    mul_apply_of_localized S T B A hB hA (fun j hS hT => hBd j hT hS) s t]
  by_cases hg : (∀ j, j ∉ T → j ∉ S → s j = t j) ∧ (∀ j, j ∈ T → j ∈ S → s j = t j)
  · obtain ⟨hout, hin⟩ := hg
    have h1 : A s (fun j => if j ∈ T ∧ j ∉ S then t j else s j) =
        A (fun j => if j ∈ S ∧ j ∉ T then t j else s j) t := by
      refine localized_apply_congr hA ?_ ?_ ?_ ?_
      · intro j hT
        simp only [hT, not_true_eq_false, and_false, ↓reduceIte]
      · intro j hT
        by_cases hS : j ∈ S
        · simp only [hT, hS, not_true_eq_false, and_false, ↓reduceIte]
          exact hin j hT hS
        · simp only [hT, hS, not_false_eq_true, and_self, ↓reduceIte]
      · intro j hT
        simp only [hT, false_and, ↓reduceIte]
      · intro j hT
        by_cases hS : j ∈ S
        · simp only [hT, hS, not_false_eq_true, and_self, ↓reduceIte]
        · simp only [hS, false_and, ↓reduceIte]
          exact hout j hT hS
    have h2 : B (fun j => if j ∈ T ∧ j ∉ S then t j else s j) t =
        B s (fun j => if j ∈ S ∧ j ∉ T then t j else s j) := by
      refine localized_apply_congr hB ?_ ?_ ?_ ?_
      · intro j hS
        simp only [hS, not_true_eq_false, and_false, ↓reduceIte]
      · intro j hS
        by_cases hT : j ∈ T
        · simp only [hT, hS, not_true_eq_false, and_false, ↓reduceIte]
          exact (hin j hT hS).symm
        · simp only [hT, hS, not_false_eq_true, and_self, ↓reduceIte]
      · intro j hS
        by_cases hT : j ∈ T
        · simp only [hT, hS, not_false_eq_true, and_self, ↓reduceIte]
        · simp only [hT, false_and, ↓reduceIte]
          exact hout j hT hS
      · intro j hS
        simp only [hS, false_and, ↓reduceIte]
    rw [h1, h2, mul_comm]
  · have hbad : ∃ j, s j ≠ t j ∧ ((j ∉ T ∧ j ∉ S) ∨ (j ∈ T ∧ j ∈ S)) := by
      by_contra hno
      apply hg
      refine ⟨fun j hT hS => ?_, fun j hT hS => ?_⟩
      · by_contra h
        exact hno ⟨j, h, Or.inl ⟨hT, hS⟩⟩
      · by_contra h
        exact hno ⟨j, h, Or.inr ⟨hT, hS⟩⟩
    obtain ⟨j, hne, hj⟩ := hbad
    have hB0 : B (fun j => if j ∈ T ∧ j ∉ S then t j else s j) t = 0 := by
      rcases hj with ⟨hT, hS⟩ | ⟨hT, hS⟩
      · refine localized_apply_eq_zero hB hS ?_
        simp only [hT, false_and, ↓reduceIte]
        exact hne
      · refine hBd j hT hS _ _ ?_
        simp only [hS, not_true_eq_false, and_false, ↓reduceIte]
        exact hne
    have hA0 : A (fun j => if j ∈ S ∧ j ∉ T then t j else s j) t = 0 := by
      rcases hj with ⟨hT, hS⟩ | ⟨hT, hS⟩
      · refine localized_apply_eq_zero hA hT ?_
        simp only [hS, false_and, ↓reduceIte]
        exact hne
      · refine hAd j hT hS _ _ ?_
        simp only [hT, not_true_eq_false, and_false, ↓reduceIte]
        exact hne
    rw [hB0, hA0, mul_zero, mul_zero]

end HeavyTail
