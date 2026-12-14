import imbrie.QRM7W9S

/-! # QRM7W9G0 · pure gap lemma for W9 G1 (log `QR_M7_W9G_log.md`). New file. -/

set_option autoImplicit false

namespace QRM7

/-- **Pure gap lemma.** For an interval `PR ⊆ ℕ` and any finite `A`, the consecutive points of
`(A ∩ PR) ∪ {min PR, max PR}` form a gap family anchoring every left tail at its left end and every right tail at
its right end, with gap length at least the tail length. -/
theorem gapPure (PR A : Finset ℕ)
    (hPR : ∀ a b u, a ∈ PR → b ∈ PR → a ≤ u → u ≤ b → u ∈ PR) :
    ∃ G : Finset (ℕ × ℕ), GapFam PR G ∧
      (∀ p e, p ∈ PR → e ∈ PR → p < e → (p ∈ A ∨ ∀ u ∈ PR, p ≤ u) →
        (∀ u, p < u → u < e → u ∉ A) → ∃ g ∈ G, g.1 = p ∧ e - p ≤ g.2 - g.1) ∧
      (∀ e r, e ∈ PR → r ∈ PR → e < r → (r ∈ A ∨ ∀ u ∈ PR, u ≤ r) →
        (∀ u, e < u → u < r → u ∉ A) → ∃ g ∈ G, g.2 = r ∧ r - e ≤ g.2 - g.1) := by
  by_cases h : PR.Nonempty
  · set m := PR.min' h with hm
    set M := PR.max' h with hM
    have hmPR : m ∈ PR := PR.min'_mem h
    have hMPR : M ∈ PR := PR.max'_mem h
    have hmle : ∀ x ∈ PR, m ≤ x := fun x hx => PR.min'_le x hx
    have hleM : ∀ x ∈ PR, x ≤ M := fun x hx => PR.le_max' x hx
    set A' : Finset ℕ := (A.filter (· ∈ PR)) ∪ {m, M} with hA'def
    have hA' : ∀ x, x ∈ A' ↔ (x ∈ A ∧ x ∈ PR) ∨ x = m ∨ x = M := by
      intro x; simp [hA'def]; tauto
    have hA'PR : ∀ x ∈ A', x ∈ PR := by
      intro x hx
      rcases (hA' x).1 hx with ⟨_, h2⟩ | rfl | rfl
      · exact h2
      · exact hmPR
      · exact hMPR
    refine ⟨(A' ×ˢ A').filter (fun g => g.1 < g.2 ∧ ∀ u ∈ A', ¬ (g.1 < u ∧ u < g.2)), ⟨?_, ?_⟩, ?_, ?_⟩
    · intro g hg g' hg' hne
      simp only [Finset.coe_filter, Finset.mem_product] at hg hg'
      refine Finset.disjoint_left.2 ?_
      intro w hw hw'
      rw [Finset.mem_Ico] at hw hw'
      apply hne
      obtain ⟨⟨ha, hb⟩, hlt, hcons⟩ := hg
      obtain ⟨⟨ha', hb'⟩, hlt', hcons'⟩ := hg'
      have h1 := hcons g'.1 ha'
      have h2 := hcons' g.1 ha
      have h3 := hcons g'.2 hb'
      have h4 := hcons' g.2 hb
      have : g.1 = g'.1 := by omega
      have : g.2 = g'.2 := by omega
      exact Prod.ext (by omega) (by omega)
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_product] at hg
      intro w hw
      rw [Finset.mem_Ico] at hw
      exact hPR g.1 g.2 w (hA'PR _ hg.1.1) (hA'PR _ hg.1.2) hw.1 hw.2.le
    · intro p e hp he hpe hpA hno
      have hpA' : p ∈ A' := by
        rw [hA']
        rcases hpA with h1 | h1
        · exact Or.inl ⟨h1, hp⟩
        · exact Or.inr (Or.inl (le_antisymm (h1 m hmPR) (hmle p hp)))
      have hS : (A'.filter (p < ·)).Nonempty :=
        ⟨M, Finset.mem_filter.2 ⟨(hA' M).2 (Or.inr (Or.inr rfl)), lt_of_lt_of_le hpe (hleM e he)⟩⟩
      set b := (A'.filter (p < ·)).min' hS with hb
      have hbS := Finset.min'_mem _ hS
      rw [← hb, Finset.mem_filter] at hbS
      refine ⟨(p, b), ?_, rfl, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hpA', hbS.1⟩, hbS.2, ?_⟩
        intro u hu ⟨h1, h2⟩
        have : b ≤ u := Finset.min'_le _ u (Finset.mem_filter.2 ⟨hu, h1⟩)
        omega
      · have : e ≤ b := by
          by_contra hlt
          replace hlt := not_le.1 hlt
          rcases (hA' b).1 hbS.1 with ⟨h1, _⟩ | h1 | h1
          · exact hno b hbS.2 hlt h1
          · have := hmle p hp; omega
          · have := hleM e he; omega
        show e - p ≤ b - p
        omega
    · intro e r he hr her hrA hno
      have hrA' : r ∈ A' := by
        rw [hA']
        rcases hrA with h1 | h1
        · exact Or.inl ⟨h1, hr⟩
        · exact Or.inr (Or.inr (le_antisymm (hleM r hr) (h1 M hMPR)))
      have hS : (A'.filter (· < r)).Nonempty :=
        ⟨m, Finset.mem_filter.2 ⟨(hA' m).2 (Or.inr (Or.inl rfl)), lt_of_le_of_lt (hmle e he) her⟩⟩
      set b := (A'.filter (· < r)).max' hS with hb
      have hbS := Finset.max'_mem _ hS
      rw [← hb, Finset.mem_filter] at hbS
      refine ⟨(b, r), ?_, rfl, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hbS.1, hrA'⟩, hbS.2, ?_⟩
        intro u hu ⟨h1, h2⟩
        have : u ≤ b := Finset.le_max' _ u (Finset.mem_filter.2 ⟨hu, h2⟩)
        omega
      · have : b ≤ e := by
          by_contra hlt
          replace hlt := not_le.1 hlt
          rcases (hA' b).1 hbS.1 with ⟨h1, _⟩ | h1 | h1
          · exact hno b hlt hbS.2 h1
          · have := hmle e he; omega
          · have := hleM r hr; omega
        show r - e ≤ r - b
        omega
  · have hE : PR = ∅ := Finset.not_nonempty_iff_eq_empty.1 h
    subst hE
    refine ⟨∅, ⟨?_, ?_⟩, ?_, ?_⟩
    · simp
    · simp
    · intro p e hp; simp at hp
    · intro e r he; simp at he

end QRM7
