import imbrie.PPDefs

/-!
# PPLemmas: proved lemmas about cells (no `sorry`)

`snap` and `preimage` are unions of cells (for disjoint stored cells).  Used by `PPInstance` (the
guard oracle `B ↦ preimage cells B (s b + 1)` is admissible) and available to the workers.
-/

namespace PP

/-- `[lo, hi]` is a union of cells (raw bounds). -/
def GoodZ (cells : List Iv) (lo hi : ℤ) : Prop :=
  ∀ d ∈ cells, (d.lo ≤ hi ∧ lo ≤ d.hi) → (lo ≤ d.lo ∧ d.hi ≤ hi)

theorem disj_of_mem {cells : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    {c d : Iv} (hc : c ∈ cells) (hd' : d ∈ cells) (hm : c.Meets d) : c = d := by
  by_contra hne
  have : Std.Symm (fun c c' : Iv => ¬ c.Meets c') := ⟨fun a b h hba => h ⟨hba.2, hba.1⟩⟩
  exact hd.forall hc hd' hne hm

theorem goodZ_stepR (cells : List Iv) (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (lo h : ℤ) (hlo : lo ≤ h) (hg : GoodZ cells lo h) : GoodZ cells lo (stepR cells h) := by
  intro d hdm hdhl
  obtain ⟨hdh, hdl⟩ := hdhl
  have hh := (stepR_gt cells h).le
  by_cases hA : d.lo ≤ h
  · obtain ⟨h1, h2⟩ := hg d hdm ⟨hA, hdl⟩
    exact ⟨h1, h2.trans hh⟩
  · simp only [not_le] at hA
    have hdle := d.le
    unfold stepR at hdh ⊢
    split at hdh
    · rename_i c hc
      have hcm := List.mem_of_find?_eq_some hc
      have hcp := List.find?_some hc
      simp only [decide_eq_true_eq] at hcp
      have hmeet : c.Meets d := ⟨by omega, by omega⟩
      have := disj_of_mem hd hcm hdm hmeet
      subst this
      exact ⟨by omega, le_rfl⟩
    · rename_i hn
      exfalso
      have := List.find?_eq_none.mp hn d hdm
      simp only [decide_eq_true_eq, not_and] at this
      have := this (by omega)
      omega

theorem goodZ_stepL (cells : List Iv) (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (l hi : ℤ) (hl : l ≤ hi) (hg : GoodZ cells l hi) : GoodZ cells (stepL cells l) hi := by
  intro d hdm hdhl
  obtain ⟨hdh, hdl⟩ := hdhl
  have hh := (stepL_lt cells l).le
  by_cases hA : l ≤ d.hi
  · obtain ⟨h1, h2⟩ := hg d hdm ⟨hdh, hA⟩
    exact ⟨hh.trans h1, h2⟩
  · simp only [not_le] at hA
    have hdle := d.le
    unfold stepL at hdl ⊢
    split at hdl
    · rename_i c hc
      have hcm := List.mem_of_find?_eq_some hc
      have hcp := List.find?_some hc
      simp only [decide_eq_true_eq] at hcp
      have hmeet : c.Meets d := ⟨by omega, by omega⟩
      have := disj_of_mem hd hcm hdm hmeet
      subst this
      exact ⟨le_rfl, by omega⟩
    · rename_i hn
      exfalso
      have := List.find?_eq_none.mp hn d hdm
      simp only [decide_eq_true_eq, not_and] at this
      have := this (by omega)
      omega

theorem goodZ_iterR (cells : List Iv) (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (lo : ℤ) (n : ℕ) : ∀ h, lo ≤ h → GoodZ cells lo h → GoodZ cells lo (iterR cells n h) := by
  induction n with
  | zero => intro h _ hg; exact hg
  | succ n ih =>
    intro h hlo hg
    exact ih _ (hlo.trans (stepR_gt cells h).le) (goodZ_stepR cells hd lo h hlo hg)

theorem goodZ_iterL (cells : List Iv) (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hi : ℤ) (n : ℕ) : ∀ l, l ≤ hi → GoodZ cells l hi → GoodZ cells (iterL cells n l) hi := by
  induction n with
  | zero => intro l _ hg; exact hg
  | succ n ih =>
    intro l hl hg
    exact ih _ ((stepL_lt cells l).le.trans hl) (goodZ_stepL cells hd l hi hl hg)

theorem foldl_min_spec (l : List Iv) : ∀ x : ℤ,
    (∀ c ∈ l, l.foldl (fun m c => min m c.lo) x ≤ c.lo) ∧
    (l.foldl (fun m c => min m c.lo) x = x ∨ ∃ c ∈ l, l.foldl (fun m c => min m c.lo) x = c.lo) := by
  induction l with
  | nil => intro x; simp
  | cons c l ih =>
    intro x
    obtain ⟨h1, h2⟩ := ih (min x c.lo)
    refine ⟨?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact (foldl_min_le l _).trans (min_le_right _ _)
      · exact h1 d hd
    · rcases h2 with h2 | ⟨e, he, h2⟩
      · simp only [List.foldl_cons]
        rcases min_choice x c.lo with h | h
        · left; rw [h2, h]
        · right; exact ⟨c, List.mem_cons_self, by rw [h2, h]⟩
      · right; exact ⟨e, List.mem_cons_of_mem _ he, by simpa using h2⟩

theorem foldl_max_spec (l : List Iv) : ∀ x : ℤ,
    (∀ c ∈ l, c.hi ≤ l.foldl (fun m c => max m c.hi) x) ∧
    (l.foldl (fun m c => max m c.hi) x = x ∨ ∃ c ∈ l, l.foldl (fun m c => max m c.hi) x = c.hi) := by
  induction l with
  | nil => intro x; simp
  | cons c l ih =>
    intro x
    obtain ⟨h1, h2⟩ := ih (max x c.hi)
    refine ⟨?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact (le_max_right _ _).trans (le_foldl_max l _)
      · exact h1 d hd
    · rcases h2 with h2 | ⟨e, he, h2⟩
      · simp only [List.foldl_cons]
        rcases max_choice x c.hi with h | h
        · left; rw [h2, h]
        · right; exact ⟨c, List.mem_cons_self, by rw [h2, h]⟩
      · right; exact ⟨e, List.mem_cons_of_mem _ he, by simpa using h2⟩

/-- `snap` is a union of cells containing `I`. -/
theorem unionOfCells_snap (cells : List Iv) (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (I : Iv) : UnionOfCells cells (snap cells I) ∧ I.Sub (snap cells I) := by
  set m := cells.filter (fun c => decide (c.Meets I)) with hm
  have hmem : ∀ c, c ∈ m ↔ c ∈ cells ∧ c.Meets I := by
    intro c; simp [hm]
  obtain ⟨L1, L2⟩ := foldl_min_spec m I.lo
  obtain ⟨H1, H2⟩ := foldl_max_spec m I.hi
  have hL : snapLo cells I = m.foldl (fun m c => min m c.lo) I.lo := rfl
  have hH : snapHi cells I = m.foldl (fun m c => max m c.hi) I.hi := rfl
  have hLI : snapLo cells I ≤ I.lo := hL ▸ foldl_min_le m _
  have hHI : I.hi ≤ snapHi cells I := hH ▸ le_foldl_max m _
  refine ⟨?_, hLI, hHI⟩
  intro d hdm hdhl
  obtain ⟨hdh, hdl⟩ := hdhl
  change snapLo cells I ≤ d.lo ∧ d.hi ≤ snapHi cells I
  change d.lo ≤ snapHi cells I at hdh
  change snapLo cells I ≤ d.hi at hdl
  by_cases hdI : d.Meets I
  · have := (hmem d).2 ⟨hdm, hdI⟩
    exact ⟨hL ▸ L1 d this, hH ▸ H1 d this⟩
  · have hdle := d.le
    have hIle := I.le
    unfold Iv.Meets at hdI
    rw [not_and_or] at hdI
    rcases hdI with h | h
    · -- I.hi < d.lo : d is to the right of I
      simp only [not_le] at h
      exfalso
      rcases H2 with h2 | ⟨c, hc, h2⟩
      · have : snapHi cells I = I.hi := hH ▸ h2
        omega
      · obtain ⟨hc1, hc2⟩ := (hmem c).1 hc
        have hch : snapHi cells I = c.hi := hH ▸ h2
        have hmeet : c.Meets d := ⟨by unfold Iv.Meets at hc2; omega, by omega⟩
        have := disj_of_mem hd hc1 hdm hmeet
        subst this
        exact absurd hc2 (by unfold Iv.Meets; omega)
    · simp only [not_le] at h
      exfalso
      rcases L2 with h2 | ⟨c, hc, h2⟩
      · have : snapLo cells I = I.lo := hL ▸ h2
        omega
      · obtain ⟨hc1, hc2⟩ := (hmem c).1 hc
        have hcl : snapLo cells I = c.lo := hL ▸ h2
        have hmeet : c.Meets d := ⟨by omega, by unfold Iv.Meets at hc2; omega⟩
        have := disj_of_mem hd hc1 hdm hmeet
        subst this
        exact absurd hc2 (by unfold Iv.Meets; omega)

/-- `preimage` is a union of cells containing `snap`. -/
theorem unionOfCells_preimage (cells : List Iv) (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (I : Iv) (d : ℕ) :
    UnionOfCells cells (preimage cells I d) ∧ (snap cells I).Sub (preimage cells I d) := by
  obtain ⟨hs, _⟩ := unionOfCells_snap cells hd I
  have hS := (snap cells I).le
  have h1 := goodZ_iterR cells hd (snap cells I).lo d (snap cells I).hi hS hs
  have h2 := goodZ_iterL cells hd (iterR cells d (snap cells I).hi) d (snap cells I).lo
    (hS.trans (le_iterR cells d _)) (by
      intro e he h3
      exact h1 e he h3)
  refine ⟨?_, iterL_le cells d _, le_iterR cells d _⟩
  intro e he h3
  exact h2 e he h3

end PP
