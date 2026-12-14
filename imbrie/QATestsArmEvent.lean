import imbrie.QATestsArmBalance
import imbrie.QATestsArmBounds

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

variable {L : ℕ}


variable {R : Finset (Fin L) → ℕ → Prop}
    {E D G A U : Finset (Fin L)} {f g : Finset (Fin L) → ℕ} {a b c : ℕ}

/-- The three mechanisms for covering an increased exterior interval.
A shell separate from the guard is appended at its own price. A shell
meeting the guard either grows from a single padded connector, or is
paid for by the collar it traverses. -/
def Exposure (R : Finset (Fin L) → ℕ → Prop)
    (E D G : Finset (Fin L)) (f g : Finset (Fin L) → ℕ)
    (a b : ℕ) (U : Finset (Fin L)) (c : ℕ) : Prop :=
  (U ⊆ E ∧ U ∩ D = ∅ ∧ g U = 0) ∨
  (∃ K ⊆ U, PV.IsIval K ∧ (K ∩ G).Nonempty ∧ U ∩ E ⊆ K ∧ R K b) ∨
  (U ∩ D = ∅ ∧ g U = 0 ∧ (U ∩ G).Nonempty ∧ R U (max b (c+a)) ∧ f U ≤ 3*a)

theorem side_step (he : BeyondGuard E G) (ha : PV.IsIval A) (hga : (A ∩ G).Nonempty)
    (hu : PV.IsIval U) (hm : (U ∩ A).Nonempty)
    (hf : f (U ∪ A) ≤ f U + f A) (hc : f U ≤ 3*c)
    (hspan : (U ∩ E).Nonempty → 8*a-2 ≤ f (U ∪ A))
    (hb : 5*b ≤ 9*a) (hba : a ≤ b) (hpos : 1 ≤ a)
    (hR : ∀ K ⊆ A, ∀ k, R K k → (U ∩ K).Nonempty → R (U ∪ K) (c+k))
    (hex : (U ∩ E).Nonempty → Exposure R E D G f g a b U c) :
    SideEvent R E D G f g b A U c := by
  by_cases hx : U ∩ E ⊆ A
  · exact Or.inl (fun _ h => side_keep h hx hf)
  have hn : (U ∩ E).Nonempty := by
    obtain ⟨x,h,-⟩ := Finset.not_subset.mp hx
    exact ⟨x,h⟩
  rcases hex hn with ⟨hu,hd,hg⟩ | ⟨K,hk,hiv,hmg,hcover,hr⟩ | ⟨hd,hg,hmg,hr,hw⟩
  · exact Or.inr ⟨hd,hg,fun _ h => side_extend h hu hm hR⟩
  · exact Or.inl (fun _ h => side_absorbed h he ha hga hx hk hiv hmg hcover hr hf
      (hspan hn) hb hpos)
  exact Or.inr ⟨hd,hg,fun _ h => side_detached h he ha hga hx hu hmg hr hf hw
    (hspan hn) hb hba hc hpos⟩

end QATests
