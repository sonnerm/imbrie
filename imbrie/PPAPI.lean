import imbrie.PPDefs

/-!
# PPAPI: the basic API of `Reg.merge`, `Reg.raise`, `opCount`, `exposedCores`, `hiddenB`

Read off the definitions of `PPDefs`; no unfolding lemmas for `round`, `scanC`, `pairStop`,
`commitAll`, `coalesce` (those belong to `PPA6`).  No `sorry`.
-/

namespace PP.API

/-! ## Generic list facts -/

theorem two_le_length {α : Type*} [DecidableEq α] {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (hne : a ≠ b) : 2 ≤ l.length := by
  have h1 : (l.erase a).length = l.length - 1 := List.length_erase_of_mem ha
  have h2 : b ∈ l.erase a := (List.mem_erase_of_ne (Ne.symm hne)).mpr hb
  have h3 := List.length_pos_of_mem h2
  have h4 := List.length_pos_of_mem ha
  omega

theorem le_foldr_max {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => exact absurd ha (by simp)
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem foldr_max_le {l : List ℕ} {n : ℕ} (h : ∀ a ∈ l, a ≤ n) : l.foldr max 0 ≤ n := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [List.foldr_cons]
    exact max_le (h x List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

/-! ## `hiddenB`, `exposedCores`, `opCount` -/

theorem hiddenB_eq_true_iff (R : Reg) (P : Core) :
    R.hiddenB P = true ↔ ∃ w ∈ R.waiting, P.iv.Sub w.iv := by
  simp [Reg.hiddenB]

theorem hiddenB_eq_false_iff (R : Reg) (P : Core) :
    R.hiddenB P = false ↔ ∀ w ∈ R.waiting, ¬ P.iv.Sub w.iv := by
  simp [Reg.hiddenB]

theorem mem_exposedCores (R : Reg) (P : Core) :
    P ∈ R.exposedCores ↔ P ∈ R.cores ∧ R.hiddenB P = false := by
  simp [Reg.exposedCores]

theorem mem_exposedCores_iff (R : Reg) (P : Core) :
    P ∈ R.exposedCores ↔ P ∈ R.cores ∧ ∀ w ∈ R.waiting, ¬ P.iv.Sub w.iv := by
  rw [mem_exposedCores, hiddenB_eq_false_iff]

theorem opCount_eq (R : Reg) : R.opCount = R.waiting.length + R.exposedCores.length := by
  simp [Reg.opCount, Reg.ops]

theorem mem_ops (R : Reg) (x : Obj) :
    x ∈ R.ops ↔ (∃ w ∈ R.waiting, x = Obj.wait w) ∨ (∃ P ∈ R.exposedCores, x = Obj.core P) := by
  simp only [Reg.ops, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨w, hw, rfl⟩ | ⟨P, hP, rfl⟩)
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr ⟨P, hP, rfl⟩
  · rintro (⟨w, hw, rfl⟩ | ⟨P, hP, rfl⟩)
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr ⟨P, hP, rfl⟩

/-! ## `merge` -/

/-- The requirement of the merged waiting object: the maximum of the requirements of the waiting
objects inside `h` and of the tags of the cores inside `h`. -/
def mergeReq (R : Reg) (h : Iv) : ℕ :=
  max (((R.waiting.filter (fun w => decide (w.iv.Sub h))).map Wait.req).foldr max 0)
    (((R.cores.filter (fun P => decide (P.iv.Sub h))).map Core.tag).foldr max 0)

theorem merge_waiting (R : Reg) (h : Iv) :
    (R.merge h).waiting =
      R.waiting.filter (fun w => !decide (w.iv.Sub h)) ++ [⟨h, mergeReq R h⟩] := rfl

@[simp] theorem merge_cores (R : Reg) (h : Iv) : (R.merge h).cores = R.cores := rfl

@[simp] theorem merge_cells (R : Reg) (h : Iv) : (R.merge h).cells = R.cells := rfl

@[simp] theorem merge_origins (R : Reg) (h : Iv) : (R.merge h).origins = R.origins := rfl

theorem mem_merge_waiting (R : Reg) (h : Iv) (w : Wait) :
    w ∈ (R.merge h).waiting ↔
      (w ∈ R.waiting ∧ ¬ w.iv.Sub h) ∨ w = ⟨h, mergeReq R h⟩ := by
  rw [merge_waiting]
  simp [List.mem_append, List.mem_filter]

theorem merge_mem_new (R : Reg) (h : Iv) : (⟨h, mergeReq R h⟩ : Wait) ∈ (R.merge h).waiting :=
  (mem_merge_waiting R h _).mpr (Or.inr rfl)

theorem mem_merge_waiting_of_not_sub {R : Reg} {h : Iv} {w : Wait} (hw : w ∈ R.waiting)
    (hs : ¬ w.iv.Sub h) : w ∈ (R.merge h).waiting :=
  (mem_merge_waiting R h w).mpr (Or.inl ⟨hw, hs⟩)

theorem le_mergeReq_wait {R : Reg} {h : Iv} {w : Wait} (hw : w ∈ R.waiting) (hs : w.iv.Sub h) :
    w.req ≤ mergeReq R h := by
  refine (le_foldr_max (l := (R.waiting.filter (fun w => decide (w.iv.Sub h))).map Wait.req)
    ?_).trans (le_max_left _ _)
  exact List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, by simpa using hs⟩, rfl⟩

theorem le_mergeReq_core {R : Reg} {h : Iv} {P : Core} (hP : P ∈ R.cores) (hs : P.iv.Sub h) :
    P.tag ≤ mergeReq R h := by
  refine (le_foldr_max (l := (R.cores.filter (fun P => decide (P.iv.Sub h))).map Core.tag)
    ?_).trans (le_max_right _ _)
  exact List.mem_map.mpr ⟨P, List.mem_filter.mpr ⟨hP, by simpa using hs⟩, rfl⟩

theorem mergeReq_le {R : Reg} {h : Iv} {n : ℕ} (hw : ∀ w ∈ R.waiting, w.iv.Sub h → w.req ≤ n)
    (hc : ∀ P ∈ R.cores, P.iv.Sub h → P.tag ≤ n) : mergeReq R h ≤ n := by
  refine max_le (foldr_max_le ?_) (foldr_max_le ?_)
  · intro a ha
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp ha
    obtain ⟨hw1, hw2⟩ := List.mem_filter.mp hw'
    exact hw w hw1 (by simpa using hw2)
  · intro a ha
    obtain ⟨P, hP', rfl⟩ := List.mem_map.mp ha
    obtain ⟨hP1, hP2⟩ := List.mem_filter.mp hP'
    exact hc P hP1 (by simpa using hP2)

/-- After a merge a core is hidden iff it was hidden or it lies in the hull. -/
theorem merge_hiddenB_iff (R : Reg) (h : Iv) (P : Core) :
    (R.merge h).hiddenB P = true ↔ R.hiddenB P = true ∨ P.iv.Sub h := by
  rw [hiddenB_eq_true_iff, hiddenB_eq_true_iff]
  constructor
  · rintro ⟨w, hw, hs⟩
    rcases (mem_merge_waiting R h w).mp hw with ⟨hw1, _⟩ | rfl
    · exact Or.inl ⟨w, hw1, hs⟩
    · exact Or.inr hs
  · rintro (⟨w, hw, hs⟩ | hs)
    · by_cases hwh : w.iv.Sub h
      · have hsub : P.iv.Sub h := ⟨by have := hs.1; have := hwh.1; omega,
          by have := hs.2; have := hwh.2; omega⟩
        exact ⟨⟨h, mergeReq R h⟩, merge_mem_new R h, hsub⟩
      · exact ⟨w, mem_merge_waiting_of_not_sub hw hwh, hs⟩
    · exact ⟨⟨h, mergeReq R h⟩, merge_mem_new R h, hs⟩

theorem mem_exposedCores_merge (R : Reg) (h : Iv) (P : Core) :
    P ∈ (R.merge h).exposedCores ↔ P ∈ R.exposedCores ∧ ¬ P.iv.Sub h := by
  rw [mem_exposedCores, mem_exposedCores]
  have := merge_hiddenB_iff R h P
  simp only [merge_cores]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · cases h3 : R.hiddenB P
      · rfl
      · simp [this.mpr (Or.inl h3)] at h2
    · intro hs
      simp [this.mpr (Or.inr hs)] at h2
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_⟩
    cases h4 : (R.merge h).hiddenB P
    · rfl
    · rcases this.mp h4 with h5 | h5
      · simp [h2] at h5
      · exact absurd h5 h3

theorem exposedCores_merge (R : Reg) (h : Iv) :
    (R.merge h).exposedCores = R.exposedCores.filter (fun P => !decide (P.iv.Sub h)) := by
  unfold Reg.exposedCores
  rw [merge_cores, List.filter_filter]
  apply List.filter_congr
  intro P _
  have := merge_hiddenB_iff R h P
  cases h1 : (R.merge h).hiddenB P <;> cases h2 : R.hiddenB P <;>
    by_cases h3 : P.iv.Sub h <;> simp_all

/-- The exact value of `opCount` after a merge. -/
theorem opCount_merge_eq (R : Reg) (h : Iv) :
    (R.merge h).opCount =
      (R.waiting.filter (fun w => !decide (w.iv.Sub h))).length + 1 +
        (R.exposedCores.filter (fun P => !decide (P.iv.Sub h))).length := by
  rw [opCount_eq, merge_waiting, exposedCores_merge]
  simp

/-- `opCount` of `R` split along the hull `h`. -/
theorem opCount_split (R : Reg) (h : Iv) :
    R.opCount =
      (R.waiting.filter (fun w => !decide (w.iv.Sub h))).length +
        (R.waiting.filter (fun w => decide (w.iv.Sub h))).length +
      ((R.exposedCores.filter (fun P => !decide (P.iv.Sub h))).length +
        (R.exposedCores.filter (fun P => decide (P.iv.Sub h))).length) := by
  rw [opCount_eq]
  have h1 := List.length_eq_length_filter_add (l := R.waiting) (fun w => decide (w.iv.Sub h))
  have h2 := List.length_eq_length_filter_add (l := R.exposedCores) (fun P => decide (P.iv.Sub h))
  omega

/-- Merging a hull that contains two distinct operational objects lowers `opCount` by at least
one.  (No hypothesis that one of the two is a waiting object is needed: two exposed cores in the
hull also become one waiting object.) -/
theorem opCount_merge_lt (R : Reg) (h : Iv) (x y : Obj) (hx : x ∈ R.ops) (hy : y ∈ R.ops)
    (hne : x ≠ y) (hxh : x.iv.Sub h) (hyh : y.iv.Sub h) :
    (R.merge h).opCount < R.opCount := by
  rw [opCount_merge_eq, opCount_split R h]
  have key : 2 ≤ (R.waiting.filter (fun w => decide (w.iv.Sub h))).length +
      (R.exposedCores.filter (fun P => decide (P.iv.Sub h))).length := by
    rcases (mem_ops R x).mp hx with ⟨w, hw, rfl⟩ | ⟨P, hP, rfl⟩ <;>
    rcases (mem_ops R y).mp hy with ⟨w', hw', rfl⟩ | ⟨P', hP', rfl⟩
    · have hw1 : w ∈ R.waiting.filter (fun w => decide (w.iv.Sub h)) :=
        List.mem_filter.mpr ⟨hw, by simpa [Obj.iv] using hxh⟩
      have hw2 : w' ∈ R.waiting.filter (fun w => decide (w.iv.Sub h)) :=
        List.mem_filter.mpr ⟨hw', by simpa [Obj.iv] using hyh⟩
      have := two_le_length hw1 hw2 (fun e => hne (by rw [e]))
      omega
    · have hw1 : w ∈ R.waiting.filter (fun w => decide (w.iv.Sub h)) :=
        List.mem_filter.mpr ⟨hw, by simpa [Obj.iv] using hxh⟩
      have hw2 : P' ∈ R.exposedCores.filter (fun P => decide (P.iv.Sub h)) :=
        List.mem_filter.mpr ⟨hP', by simpa [Obj.iv] using hyh⟩
      have := List.length_pos_of_mem hw1
      have := List.length_pos_of_mem hw2
      omega
    · have hw1 : P ∈ R.exposedCores.filter (fun P => decide (P.iv.Sub h)) :=
        List.mem_filter.mpr ⟨hP, by simpa [Obj.iv] using hxh⟩
      have hw2 : w' ∈ R.waiting.filter (fun w => decide (w.iv.Sub h)) :=
        List.mem_filter.mpr ⟨hw', by simpa [Obj.iv] using hyh⟩
      have := List.length_pos_of_mem hw1
      have := List.length_pos_of_mem hw2
      omega
    · have hw1 : P ∈ R.exposedCores.filter (fun P => decide (P.iv.Sub h)) :=
        List.mem_filter.mpr ⟨hP, by simpa [Obj.iv] using hxh⟩
      have hw2 : P' ∈ R.exposedCores.filter (fun P => decide (P.iv.Sub h)) :=
        List.mem_filter.mpr ⟨hP', by simpa [Obj.iv] using hyh⟩
      have := two_le_length hw1 hw2 (fun e => hne (by rw [e]))
      omega
  omega

/-! ## `raise` -/

@[simp] theorem raise_cores (R : Reg) (C : Iv) (b : ℕ) : (R.raise C b).cores = R.cores := rfl

@[simp] theorem raise_cells (R : Reg) (C : Iv) (b : ℕ) : (R.raise C b).cells = R.cells := rfl

@[simp] theorem raise_origins (R : Reg) (C : Iv) (b : ℕ) : (R.raise C b).origins = R.origins := rfl

theorem raise_waiting (R : Reg) (C : Iv) (b : ℕ) :
    (R.raise C b).waiting = R.waiting.map (fun w => if w.iv = C then ⟨w.iv, b⟩ else w) := rfl

/-- The waiting intervals, as a list, are unchanged by a raise. -/
theorem raise_waiting_iv (R : Reg) (C : Iv) (b : ℕ) :
    (R.raise C b).waiting.map Wait.iv = R.waiting.map Wait.iv := by
  rw [raise_waiting, List.map_map]
  apply List.map_congr_left
  intro w _
  by_cases h : w.iv = C <;> simp [h]

theorem raise_waiting_length (R : Reg) (C : Iv) (b : ℕ) :
    (R.raise C b).waiting.length = R.waiting.length := by
  rw [raise_waiting, List.length_map]

/-- The requirement of the named waiting object becomes `b`. -/
theorem raise_mem_of_eq {R : Reg} {C : Iv} {b : ℕ} {w : Wait} (hw : w ∈ R.waiting)
    (h : w.iv = C) : (⟨w.iv, b⟩ : Wait) ∈ (R.raise C b).waiting := by
  rw [raise_waiting]
  exact List.mem_map.mpr ⟨w, hw, by simp [h]⟩

/-- The other waiting objects are unchanged. -/
theorem raise_mem_of_ne {R : Reg} {C : Iv} {b : ℕ} {w : Wait} (hw : w ∈ R.waiting)
    (h : w.iv ≠ C) : w ∈ (R.raise C b).waiting := by
  rw [raise_waiting]
  exact List.mem_map.mpr ⟨w, hw, by simp [h]⟩

theorem mem_raise_waiting (R : Reg) (C : Iv) (b : ℕ) (w : Wait) :
    w ∈ (R.raise C b).waiting ↔
      (∃ v ∈ R.waiting, v.iv ≠ C ∧ w = v) ∨ (∃ v ∈ R.waiting, v.iv = C ∧ w = ⟨v.iv, b⟩) := by
  rw [raise_waiting, List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    by_cases h : v.iv = C
    · exact Or.inr ⟨v, hv, h, by simp [h]⟩
    · exact Or.inl ⟨v, hv, h, by simp [h]⟩
  · rintro (⟨v, hv, h, hw⟩ | ⟨v, hv, h, hw⟩)
    · exact ⟨v, hv, by rw [hw]; simp [h]⟩
    · exact ⟨v, hv, by rw [hw]; simp [h]⟩

theorem raise_hiddenB (R : Reg) (C : Iv) (b : ℕ) (P : Core) :
    (R.raise C b).hiddenB P = R.hiddenB P := by
  have h : (R.raise C b).waiting.map Wait.iv = R.waiting.map Wait.iv := raise_waiting_iv R C b
  unfold Reg.hiddenB
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hw, hs⟩
    have : w.iv ∈ R.waiting.map Wait.iv := h ▸ List.mem_map_of_mem hw
    obtain ⟨v, hv, hve⟩ := List.mem_map.mp this
    exact ⟨v, hv, by rw [hve]; exact hs⟩
  · rintro ⟨w, hw, hs⟩
    have : w.iv ∈ (R.raise C b).waiting.map Wait.iv := h ▸ List.mem_map_of_mem hw
    obtain ⟨v, hv, hve⟩ := List.mem_map.mp this
    exact ⟨v, hv, by rw [hve]; exact hs⟩

theorem raise_exposedCores (R : Reg) (C : Iv) (b : ℕ) :
    (R.raise C b).exposedCores = R.exposedCores := by
  unfold Reg.exposedCores
  simp only [raise_cores, raise_hiddenB]

theorem raise_opCount (R : Reg) (C : Iv) (b : ℕ) : (R.raise C b).opCount = R.opCount := by
  rw [opCount_eq, opCount_eq, raise_waiting_length, raise_exposedCores]

end PP.API
