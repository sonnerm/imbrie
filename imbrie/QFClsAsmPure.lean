import Mathlib.Data.Finset.Max

/-! # QFClsAsmPure · `tails_pure` (cls round 3, worker `QFClsAsm`)

Pure finite-set lemma behind the assembly `QFClsR3S.AsmStmt` (log `QF_CLS_log_r3.md` §3.1). New file. -/

set_option autoImplicit false

namespace QFClsAsmPure

/-- Left core: one side of the node's hull gives a gap `m` to the right of `πa`; either a left tail ending at `m`
or a right tail starting at `πa` and ending at or after `m`. -/
theorem leftcore (A R : Finset ℕ) (H : ℕ → Prop) (hH : ∀ u v w, H u → H w → u ≤ v → v ≤ w → H v)
    (hAR : A ⊆ R) (πa m x₀ : ℕ) (hπa : πa ∈ R) (hm : m ∈ R) (hHa : H πa) (hH0 : H x₀)
    (hlt : πa < m) (hmx : m ≤ x₀) (hQL : ∀ u ∈ A, ¬ (πa < u ∧ u < x₀))
    (u₀ : ℕ) (hu₀H : H u₀) (hu₀R : u₀ ∈ R)
    (hu₀ : u₀ ∈ A ∨ (∀ v ∈ R, u₀ ≤ v) ∨ (∀ v ∈ R, v ≤ u₀)) :
    (∃ p, H p ∧ p ∈ R ∧ p < m ∧ (p ∈ A ∨ ∀ v ∈ R, p ≤ v) ∧ (∀ v, p < v → v < m → v ∉ A) ∧ p ≤ πa) ∨
    (∃ r, H r ∧ r ∈ R ∧ m ≤ r ∧ (r ∈ A ∨ ∀ v ∈ R, v ≤ r) ∧ (∀ v, πa < v → v < r → v ∉ A)) := by
  classical
  have hq : ∀ v ∈ A, πa < v → x₀ ≤ v := by
    intro v hv h1
    by_contra h2
    exact hQL v hv ⟨h1, by omega⟩
  -- right tail from a nonempty `E`
  have rightE : ∀ hE : (A.filter (fun v => πa < v)).Nonempty,
      (A.filter (fun v => πa < v)).min' hE ≤ u₀ →
      (∃ r, H r ∧ r ∈ R ∧ m ≤ r ∧ (r ∈ A ∨ ∀ v ∈ R, v ≤ r) ∧ (∀ v, πa < v → v < r → v ∉ A)) := by
    intro hE hle
    refine ⟨(A.filter (fun v => πa < v)).min' hE, ?_, ?_, ?_, Or.inl ?_, ?_⟩
    · have hmem := Finset.min'_mem _ hE
      rw [Finset.mem_filter] at hmem
      exact hH x₀ _ u₀ hH0 hu₀H (hq _ hmem.1 hmem.2) hle
    · have hmem := Finset.min'_mem _ hE
      rw [Finset.mem_filter] at hmem
      exact hAR hmem.1
    · have hmem := Finset.min'_mem _ hE
      rw [Finset.mem_filter] at hmem
      have := hq _ hmem.1 hmem.2
      omega
    · have hmem := Finset.min'_mem _ hE
      rw [Finset.mem_filter] at hmem
      exact hmem.1
    · intro v hv1 hv2 hvA
      have : (A.filter (fun v => πa < v)).min' hE ≤ v :=
        Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hvA, hv1⟩)
      omega
  have leftD : ∀ hD : (A.filter (fun v => v ≤ πa)).Nonempty,
      u₀ ≤ (A.filter (fun v => v ≤ πa)).max' hD →
      (∃ p, H p ∧ p ∈ R ∧ p < m ∧ (p ∈ A ∨ ∀ v ∈ R, p ≤ v) ∧ (∀ v, p < v → v < m → v ∉ A) ∧ p ≤ πa) := by
    intro hD hle
    have hmem := Finset.max'_mem _ hD
    rw [Finset.mem_filter] at hmem
    refine ⟨(A.filter (fun v => v ≤ πa)).max' hD, ?_, hAR hmem.1, ?_, Or.inl hmem.1, ?_, hmem.2⟩
    · exact hH u₀ _ πa hu₀H hHa hle hmem.2
    · omega
    · intro v hv1 hv2 hvA
      by_cases hv : v ≤ πa
      · have : v ≤ (A.filter (fun v => v ≤ πa)).max' hD :=
          Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hvA, hv⟩)
        omega
      · have := hq v hvA (by omega)
        omega
  rcases hu₀ with hA | hlo | hhi
  · by_cases hu : πa < u₀
    · have hE : (A.filter (fun v => πa < v)).Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨hA, hu⟩⟩
      exact Or.inr (rightE hE (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hA, hu⟩)))
    · have hD : (A.filter (fun v => v ≤ πa)).Nonempty :=
        ⟨u₀, Finset.mem_filter.mpr ⟨hA, by omega⟩⟩
      exact Or.inl (leftD hD (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hA, by omega⟩)))
  · by_cases hD : (A.filter (fun v => v ≤ πa)).Nonempty
    · have hmem := Finset.max'_mem _ hD
      rw [Finset.mem_filter] at hmem
      exact Or.inl (leftD hD (hlo _ (hAR hmem.1)))
    · left
      have hle : u₀ ≤ πa := hlo _ hπa
      refine ⟨u₀, hu₀H, hu₀R, by omega, Or.inr hlo, ?_, hle⟩
      intro v hv1 hv2 hvA
      by_cases hv : v ≤ πa
      · exact hD ⟨v, Finset.mem_filter.mpr ⟨hvA, hv⟩⟩
      · have := hq v hvA (by omega)
        omega
  · by_cases hE : (A.filter (fun v => πa < v)).Nonempty
    · have hmem := Finset.min'_mem _ hE
      rw [Finset.mem_filter] at hmem
      exact Or.inr (rightE hE (hhi _ (hAR hmem.1)))
    · right
      refine ⟨u₀, hu₀H, hu₀R, hhi m hm, Or.inr hhi, ?_⟩
      intro v hv1 hv2 hvA
      exact hE ⟨v, Finset.mem_filter.mpr ⟨hvA, hv1⟩⟩

/-- Right core (mirror of `leftcore`). -/
theorem rightcore (A R : Finset ℕ) (H : ℕ → Prop) (hH : ∀ u v w, H u → H w → u ≤ v → v ≤ w → H v)
    (hAR : A ⊆ R) (πb m x₁ : ℕ) (hπb : πb ∈ R) (hm : m ∈ R) (hHb : H πb) (hH1 : H x₁)
    (hlt : m < πb) (hmx : x₁ ≤ m) (hQR : ∀ u ∈ A, ¬ (x₁ < u ∧ u < πb))
    (u₀ : ℕ) (hu₀H : H u₀) (hu₀R : u₀ ∈ R)
    (hu₀ : u₀ ∈ A ∨ (∀ v ∈ R, u₀ ≤ v) ∨ (∀ v ∈ R, v ≤ u₀)) :
    (∃ r, H r ∧ r ∈ R ∧ m < r ∧ (r ∈ A ∨ ∀ v ∈ R, v ≤ r) ∧ (∀ v, m < v → v < r → v ∉ A) ∧ πb ≤ r) ∨
    (∃ p, H p ∧ p ∈ R ∧ p ≤ m ∧ (p ∈ A ∨ ∀ v ∈ R, p ≤ v) ∧ (∀ v, p < v → v < πb → v ∉ A)) := by
  classical
  have hq : ∀ v ∈ A, v < πb → v ≤ x₁ := by
    intro v hv h1
    by_contra h2
    exact hQR v hv ⟨by omega, h1⟩
  -- left tail from a nonempty `E'`
  have leftE : ∀ hE : (A.filter (fun v => v < πb)).Nonempty,
      u₀ ≤ (A.filter (fun v => v < πb)).max' hE →
      (∃ p, H p ∧ p ∈ R ∧ p ≤ m ∧ (p ∈ A ∨ ∀ v ∈ R, p ≤ v) ∧ (∀ v, p < v → v < πb → v ∉ A)) := by
    intro hE hle
    have hmem := Finset.max'_mem _ hE
    rw [Finset.mem_filter] at hmem
    have h1 := hq _ hmem.1 hmem.2
    refine ⟨(A.filter (fun v => v < πb)).max' hE, ?_, hAR hmem.1, by omega, Or.inl hmem.1, ?_⟩
    · exact hH u₀ _ x₁ hu₀H hH1 hle h1
    · intro v hv1 hv2 hvA
      have : v ≤ (A.filter (fun v => v < πb)).max' hE :=
        Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hvA, hv2⟩)
      omega
  have rightD : ∀ hD : (A.filter (fun v => πb ≤ v)).Nonempty,
      (A.filter (fun v => πb ≤ v)).min' hD ≤ u₀ →
      (∃ r, H r ∧ r ∈ R ∧ m < r ∧ (r ∈ A ∨ ∀ v ∈ R, v ≤ r) ∧ (∀ v, m < v → v < r → v ∉ A) ∧ πb ≤ r) := by
    intro hD hle
    have hmem := Finset.min'_mem _ hD
    rw [Finset.mem_filter] at hmem
    refine ⟨(A.filter (fun v => πb ≤ v)).min' hD, ?_, hAR hmem.1, by omega, Or.inl hmem.1, ?_, hmem.2⟩
    · exact hH πb _ u₀ hHb hu₀H hmem.2 hle
    · intro v hv1 hv2 hvA
      by_cases hv : v < πb
      · have := hq v hvA hv
        omega
      · have : (A.filter (fun v => πb ≤ v)).min' hD ≤ v :=
          Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hvA, by omega⟩)
        omega
  rcases hu₀ with hA | hlo | hhi
  · by_cases hu : u₀ < πb
    · have hE : (A.filter (fun v => v < πb)).Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨hA, hu⟩⟩
      exact Or.inr (leftE hE (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hA, hu⟩)))
    · have hD : (A.filter (fun v => πb ≤ v)).Nonempty :=
        ⟨u₀, Finset.mem_filter.mpr ⟨hA, by omega⟩⟩
      exact Or.inl (rightD hD (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hA, by omega⟩)))
  · by_cases hE : (A.filter (fun v => v < πb)).Nonempty
    · have hmem := Finset.max'_mem _ hE
      rw [Finset.mem_filter] at hmem
      exact Or.inr (leftE hE (hlo _ (hAR hmem.1)))
    · right
      refine ⟨u₀, hu₀H, hu₀R, hlo m hm, Or.inr hlo, ?_⟩
      intro v hv1 hv2 hvA
      exact hE ⟨v, Finset.mem_filter.mpr ⟨hvA, hv2⟩⟩
  · by_cases hD : (A.filter (fun v => πb ≤ v)).Nonempty
    · have hmem := Finset.min'_mem _ hD
      rw [Finset.mem_filter] at hmem
      exact Or.inl (rightD hD (hhi _ (hAR hmem.1)))
    · left
      have hle : πb ≤ u₀ := hhi _ hπb
      refine ⟨u₀, hu₀H, hu₀R, by omega, Or.inr hhi, ?_, hle⟩
      intro v hv1 hv2 hvA
      by_cases hv : v < πb
      · have := hq v hvA hv
        omega
      · exact hD ⟨v, Finset.mem_filter.mpr ⟨hvA, by omega⟩⟩

/-- **`tails_pure`** (frozen statement of the round-3 brief). -/
theorem tails_pure (A R : Finset ℕ) (H : ℕ → Prop)
    (hH : ∀ u v w, H u → H w → u ≤ v → v ≤ w → H v) (hAR : A ⊆ R)
    (hR : ∀ a b u, a ∈ R → b ∈ R → a ≤ u → u ≤ b → u ∈ R)
    (n πa πb x₀ x₁ : ℕ) (hπa : πa ∈ R) (hπb : πb ∈ R) (hHa : H πa) (hHb : H πb)
    (hH0 : H x₀) (hH1 : H x₁) (_hx : x₀ ≤ x₁) (hab : πa ≤ πb) (hn : n ≤ 2 * (πb - πa)) (hn0 : 0 < n)
    (hside : 3 * n ≤ 15 * (x₀ - πa) ∨ 3 * n ≤ 15 * (πb - x₁))
    (hQL : ∀ u ∈ A, ¬ (πa < u ∧ u < x₀)) (hQR : ∀ u ∈ A, ¬ (x₁ < u ∧ u < πb))
    (u₀ : ℕ) (hu₀H : H u₀) (hu₀R : u₀ ∈ R)
    (hu₀ : u₀ ∈ A ∨ (∀ v ∈ R, u₀ ≤ v) ∨ (∀ v ∈ R, v ≤ u₀)) :
    (∃ p e, H p ∧ p ∈ R ∧ e ∈ R ∧ p < e ∧ (p ∈ A ∨ ∀ v ∈ R, p ≤ v) ∧ (∀ v, p < v → v < e → v ∉ A) ∧
        3 * n ≤ 15 * (e - p)) ∨
    (∃ e r, H r ∧ e ∈ R ∧ r ∈ R ∧ e < r ∧ (r ∈ A ∨ ∀ v ∈ R, v ≤ r) ∧ (∀ v, e < v → v < r → v ∉ A) ∧
        3 * n ≤ 15 * (r - e)) := by
  have hab' : πa < πb := by omega
  rcases hside with hs | hs
  · -- left case
    have hax : πa < x₀ := by omega
    obtain ⟨m, hmR, hlt, hmx, hmlen⟩ : ∃ m, m ∈ R ∧ πa < m ∧ m ≤ x₀ ∧ 3 * n ≤ 15 * (m - πa) := by
      by_cases h0 : x₀ ∈ R
      · exact ⟨x₀, h0, hax, le_rfl, hs⟩
      · have hb : πb < x₀ := by
          by_contra hc
          exact h0 (hR πa πb x₀ hπa hπb (by omega) (by omega))
        exact ⟨πb, hπb, hab', by omega, by omega⟩
    rcases leftcore A R H hH hAR πa m x₀ hπa hmR hHa hH0 hlt hmx hQL u₀ hu₀H hu₀R hu₀ with
      ⟨p, hp, hpR, hpm, hpA, hgap, hpa⟩ | ⟨r, hr, hrR, hmr, hrA, hgap⟩
    · exact Or.inl ⟨p, m, hp, hpR, hmR, hpm, hpA, hgap, by omega⟩
    · exact Or.inr ⟨πa, r, hr, hπa, hrR, by omega, hrA, hgap, by omega⟩
  · -- right case
    have hxb : x₁ < πb := by omega
    obtain ⟨m, hmR, hlt, hmx, hmlen⟩ : ∃ m, m ∈ R ∧ m < πb ∧ x₁ ≤ m ∧ 3 * n ≤ 15 * (πb - m) := by
      by_cases h0 : x₁ ∈ R
      · exact ⟨x₁, h0, hxb, le_rfl, hs⟩
      · have hb : x₁ < πa := by
          by_contra hc
          exact h0 (hR πa πb x₁ hπa hπb (by omega) (by omega))
        exact ⟨πa, hπa, hab', by omega, by omega⟩
    rcases rightcore A R H hH hAR πb m x₁ hπb hmR hHb hH1 hlt hmx hQR u₀ hu₀H hu₀R hu₀ with
      ⟨r, hr, hrR, hmr, hrA, hgap, hbr⟩ | ⟨p, hp, hpR, hpm, hpA, hgap⟩
    · exact Or.inr ⟨m, r, hr, hmR, hrR, hmr, hrA, hgap, by omega⟩
    · exact Or.inl ⟨p, πb, hp, hpR, hπb, by omega, hpA, hgap, by omega⟩

end QFClsAsmPure
