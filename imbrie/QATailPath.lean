import imbrie.QATailSpine

/-! # Transfer of the word and seed invariant to a selected frame position -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QATail

variable {L : ℕ} {τ : QPBXTC.CLEx L} {fs : List (QFClsTrS.Frame L)}
variable {R : Seed.Rel L} {t : QUBxTree.AT} {p : List ℕ}

theorem Aligned.child {f : QFClsTrS.Frame L} (h : Aligned R t (QPBXTC.CLEx.lforgetC (f.plug τ)))
    (hl : Live t) : ∃ y, QUY1Tree.sub t (offset f) = some y ∧ Aligned R y (QPBXTC.CLEx.lforgetC τ) := by
  cases f with
  | un k =>
    cases k <;> simp only [QFClsTrS.Frame.plug, QPBXTC.CLEx.lforgetC] at h <;> rcases h with h|⟨l,h⟩ <;>
      cases h <;> first | exact False.elim (leaf_dead hl) | exact ⟨_,rfl,.inl (by assumption)⟩
  | wseed =>
    simp only [QFClsTrS.Frame.plug, QPBXTC.CLEx.lforgetC] at h
    rcases h with h | ⟨l,h⟩
    · cases h with
      | leaf => exact False.elim (leaf_dead hl)
      | word hs _ _ => exact ⟨_,rfl,.inl hs⟩
    · cases h
  | wgen _ _ _ _ _ _ _ _ _ _ k =>
    simp only [QFClsTrS.Frame.plug, QPBXTC.CLEx.lforgetC] at h
    rcases h with h | ⟨l,h⟩
    · cases h with
      | leaf => exact False.elim (leaf_dead hl)
      | word _ hg _ =>
        obtain ⟨y,hy,ha⟩ := generator_at hg k
        simp only [Function.update_self] at ha
        exact ⟨y,hy,ha⟩
    · cases h
  | sprin =>
    simp only [QFClsTrS.Frame.plug, QPBXTC.CLEx.lforgetC] at h
    rcases h with h | ⟨l,h⟩
    · cases h
      exact False.elim (leaf_dead hl)
    · cases h with
      | cons hp _ _ => exact ⟨_,rfl,.inl hp⟩
  | sconn _ _ _ _ _ _ _ _ _ _ _ _ _ k =>
    simp only [QFClsTrS.Frame.plug, QPBXTC.CLEx.lforgetC] at h
    rcases h with h | ⟨l,h⟩
    · cases h
      exact False.elim (leaf_dead hl)
    · cases h with
      | cons _ hc _ =>
        obtain ⟨y,hy,ha⟩ := connector_at hc k
        simp only [Function.update_self] at ha
        exact ⟨y,hy,.inl ha⟩

theorem Live.of_sub {x : QUBxTree.AT} {n : ℕ} (h : QUY1Tree.sub t (p ++ [n]) = some x) :
    Live t := by
  have aux : ∀ l : List ℕ, l ≠ [] → QUY1Tree.sub t l = some x → Live t := by
    rintro (_|⟨k,l⟩) hn hs
    · exact False.elim (hn rfl)
    · rw [QUY1Tree.sub] at hs
      cases hk : QUY1Tree.child t k with
      | none => simp [hk] at hs
      | some y => exact ⟨k,y,hk⟩
  exact aux _ (by simp) h

theorem Aligned.path {x : QUBxTree.AT} {n : ℕ}
    (h : Aligned R t (QPBXTC.CLEx.lforgetC (QFClsTrS.plugAll fs τ)))
    (hl : QUY1Tree.sub t (steps fs ++ p ++ [n]) = some x) :
    ∃ y, QUY1Tree.sub t (steps fs) = some y ∧ Aligned R y (QPBXTC.CLEx.lforgetC τ) ∧ Live y := by
  induction fs generalizing t with
  | nil => exact ⟨t, rfl, h, Live.of_sub hl⟩
  | cons f fs ih =>
    obtain ⟨u,hu,ha⟩ := Aligned.child (f := f) h (Live.of_sub hl)
    have eq : steps (f :: fs) = offset f ++ steps fs := by simp [steps]
    rw [eq, List.append_assoc, List.append_assoc, QUY1Tree.sub_append, hu, Option.bind_some,
      ← List.append_assoc] at hl
    obtain ⟨y, hy, he, hlive⟩ := ih ha hl
    refine ⟨y, ?_, he, hlive⟩
    rw [eq, QUY1Tree.sub_append, hu]
    exact hy

end QATail
