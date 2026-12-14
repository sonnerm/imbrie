import imbrie.QATailBarrier

/-! # The first splitting shell changes a spin between the two cells -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QATail
variable {R : Finset ℕ} {a b : ℕ}

theorem fork_interval {C D : Finset ℕ} (hr : QUPortLen.IvN R) (hc : QUPortLen.IvN C) (hd : QUPortLen.IvN D)
    (ha : a ∈ C) (hb : b ∈ D) (hbc : b ∉ C) (had : a ∉ D)
    (ha' : a ∉ R)
    {x y : ℕ} (hx : x ∈ C) (hx' : x ∈ R) (hy : y ∈ D) (hy' : y ∈ R) :
    x ∈ middle a b := by
  have hab : a ≠ b := fun h => hbc (h ▸ ha)
  have h2 : ¬ (x ≤ a ∧ a ≤ y) := fun h => ha' (hr x hx' y hy' a h.1 h.2)
  have h3 : ¬ (y ≤ a ∧ a ≤ x) := fun h => ha' (hr y hy' x hx' a h.1 h.2)
  have h4 : ¬ (a ≤ b ∧ b ≤ x) := fun h => hbc (hc a ha x hx b h.1 h.2)
  have h5 : ¬ (x ≤ b ∧ b ≤ a) := fun h => hbc (hc x hx a ha b h.1 h.2)
  have h6 : ¬ (b ≤ a ∧ a ≤ y) := fun h => had (hd b hb y hy a h.1 h.2)
  have h7 : ¬ (y ≤ a ∧ a ≤ b) := fun h => had (hd y hy b hb a h.1 h.2)
  rw [middle_iff]
  omega

theorem fork {m : ℕ} {D : Fin m → Finset ℕ} {change : ℕ → Prop}
    (hr : QUPortLen.IvN R) (hd : ∀ k, QUPortLen.IvN (D k))
    (port : ∀ k, ∃ x ∈ R, x ∈ D k ∧ change x)
    (ha : a ∈ R ∪ Finset.univ.biUnion D) (hb : b ∈ R ∪ Finset.univ.biUnion D)
    (no : ∀ k, a ∈ D k → b ∉ D k) :
    (a ∈ R ∧ b ∈ R) ∨ ∃ x ∈ middle a b, change x := by
  have pick : ∀ {v}, v ∈ R ∪ Finset.univ.biUnion D → v ∉ R → ∃ k, v ∈ D k := by
    intro v h hn
    obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp h).resolve_left hn)
    exact ⟨k,hk⟩
  by_cases h1 : a ∈ R
  · by_cases h2 : b ∈ R
    · exact .inl ⟨h1,h2⟩
    obtain ⟨k,hk⟩ := pick hb h2
    obtain ⟨x,hx,hm,hch⟩ := port k
    exact .inr ⟨x,overlap hr (hd k) h1 hk h2 (fun h => no k h hk) hx hm,hch⟩
  obtain ⟨k,hk⟩ := pick ha h1
  obtain ⟨x,hx,hm,hch⟩ := port k
  by_cases h2 : b ∈ R
  · exact .inr ⟨x,overlap (hd k) hr hk h2 (no k hk) h1 hm hx,hch⟩
  obtain ⟨l,hl⟩ := pick hb h2
  obtain ⟨_,hy,hn,_⟩ := port l
  exact .inr ⟨x,fork_interval hr (hd k) (hd l) hk hl (no k hk)
    (fun h => no l h hl) h1 hm hx hn hy,hch⟩

end QATail
