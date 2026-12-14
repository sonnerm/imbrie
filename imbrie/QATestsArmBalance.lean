import imbrie.QATestsArmBudget

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

variable {L : ℕ}


variable {R : Finset (Fin L) → ℕ → Prop}
    {E D G A U : Finset (Fin L)} {f g : Finset (Fin L) → ℕ} {b d p c : ℕ}

/-- Both prices fit into the degree of the single pending word. -/
def ArmBalance (R : Finset (Fin L) → ℕ → Prop) (E D G : Finset (Fin L))
    (f g : Finset (Fin L) → ℕ) (b : ℕ) (A : Finset (Fin L)) (d : ℕ) : Prop :=
  ∃ p q : ℕ, p+q ≤ 3*d ∧ SideBudget R E G f b A p ∧ SideBudget R D G g b A q

/-- A connector can be charged to traversed collar cells. When the
whole shell is charged to one side, it avoids the other side entirely. -/
def SideEvent (R : Finset (Fin L) → ℕ → Prop) (E D G : Finset (Fin L))
    (f g : Finset (Fin L) → ℕ) (b : ℕ) (A U : Finset (Fin L)) (c : ℕ) : Prop :=
  (∀ p, SideBudget R E G f b A p → SideBudget R E G f b (U ∪ A) (p + f U)) ∨
  (U ∩ D = ∅ ∧ g U = 0 ∧
    ∀ p, SideBudget R E G f b A p → SideBudget R E G f b (U ∪ A) (p + 3*c))

theorem balance_advance
    (h : ArmBalance R E D G f g b A d)
    (hg : g (U ∪ A) ≤ g U + g A)
    (hc : f U + g U ≤ 3*c)
    (he : SideEvent R E D G f g b A U c)
    (hd : SideEvent R D E G g f b A U c) :
    ArmBalance R E D G f g b (U ∪ A) (c+d) := by
  obtain ⟨p,q,hpq,hp,hq⟩ := h
  rcases he with he | ⟨hud,hgu,he⟩
  · rcases hd with hd | ⟨hue,hfu,hd⟩
    · exact ⟨p+f U,q+g U,by omega,he p hp,hd q hq⟩
    exact ⟨p,q+3*c,by omega,by simpa only [hfu,Nat.add_zero] using he p hp,hd q hq⟩
  have h' : U ∩ D ⊆ A := by rw [hud]; exact Finset.empty_subset _
  exact ⟨p+3*c,q,by omega,he p hp,by simpa only [hgu,Nat.add_zero] using side_keep hq h' hg⟩

theorem balance_seed
    (he : A ∩ E = ∅) (hd : A ∩ D = ∅)
    (h : f A + g A ≤ 3*d) : ArmBalance R E D G f g b A d :=
  ⟨f A,g A,h,Or.inl ⟨he,le_rfl⟩,Or.inl ⟨hd,le_rfl⟩⟩

theorem balance_map {R' : Finset (Fin L) → ℕ → Prop}
    (h : ArmBalance R E D G f g b A d)
    (hR : ∀ K ⊆ A, ∀ q ≥ b, R K q → R' K q) :
    ArmBalance R' E D G f g b A d := by
  obtain ⟨p,q,hpq,hp,hq⟩ := h
  exact ⟨p,q,hpq,side_map hp hR,side_map hq hR⟩

end QATests
