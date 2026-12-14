import imbrie.PPA1Fuel
import imbrie.PPA2

/-!
# PPA4a: `WFReg` through G1, G2 and the stops/raise of a round

The invariant carried through `coalesce` is `WFPre par k R`: `WFReg par k R` without
`wait_disjoint` (the waiting intervals may overlap or touch right after G1 or a merge).  The
disjointness is recovered from stability (`wait_disjoint_of_stable`).

Field by field, for `merge h`, `raise C b`, `g1`:
* `k1 k2 k3 k5 tag_sched cells_disjoint`: only `cores`/`cells` are mentioned; literally unchanged
  by all three operations.
* `k4`: merge needs `R.NoCut h`; raise: waiting intervals unchanged; g1: seeds are unions of cells,
  so `NoCut` by `A2_unionOfCells_noCut`.
* `w` (floor): merge needs a waiting object inside `h` (its mass is below the new mass); raise: the
  new requirement is `b > a_{k-1}`; g1: the new objects have requirement `b`.
* `o`: merge: a waiting object inside `h` is replaced by the one on `h`; raise: intervals unchanged;
  g1: the new origins sit in the new waiting objects, the old ones in old waiting objects.
-/

namespace PP.A4a

/-- `WFReg` without `wait_disjoint`. -/
structure WFPre (par : RegParams) (k : ℕ) (R : Reg) : Prop where
  k1 : R.K1 par
  k2 : R.K2
  k3 : R.K3 par
  k4 : R.K4
  k5 : R.K5 par k
  tag_sched : R.TagSched par k
  w : R.WFloor par k
  cells_disjoint : R.cells.Pairwise (fun c c' => ¬ c.Meets c')
  o : R.OriginOK

theorem WFReg.toPre {par : RegParams} {k : ℕ} {R : Reg} (h : WFReg par k R) : WFPre par k R :=
  ⟨h.k1, h.k2, h.k3, h.k4, h.k5, h.tag_sched, h.w, h.cells_disjoint, h.o⟩

/-! ## Constants -/

theorem a_lt_succ (par : RegParams) (n : ℕ) : par.a n < par.a (n + 1) := by
  have h := par.lo_ratio n
  have h1 : (0 : ℝ) < par.a n := by exact_mod_cast par.a_pos n
  have h2 := par.qm_gt
  have : (par.a n : ℝ) < par.a (n + 1) := lt_of_lt_of_le (lt_mul_of_one_lt_left h1 h2) h
  exact_mod_cast this

theorem a_lt_cfg_b (par : RegParams) (k : ℕ) : par.a k < (par.cfg k).b := by
  show par.a k < par.a (k + 2)
  exact (a_lt_succ par k).trans (a_lt_succ par (k + 1))

theorem len_le_of_sub {I J : Iv} (h : I.Sub J) : I.len ≤ J.len := by
  obtain ⟨h1, h2⟩ := h
  simp only [Iv.len]
  omega

/-! ## 1. Merge -/

/-- **(1) `merge` preserves `WFPre`**, given that the hull cuts no core and contains a waiting
object. -/
theorem wfPre_merge (par : RegParams) (k : ℕ) (R : Reg) (h : Iv) (hP : WFPre par k R)
    (hNC : R.NoCut h) (hw : ∃ w ∈ R.waiting, w.iv.Sub h) : WFPre par k (R.merge h) := by
  refine ⟨hP.k1, hP.k2, hP.k3, A2_merge_K4 R h hP.k4 hNC, hP.k5, hP.tag_sched, ?_,
    hP.cells_disjoint, ?_⟩
  · intro v hv
    rcases (API.mem_merge_waiting R h v).mp hv with ⟨hv, _⟩ | rfl
    · exact hP.w v hv
    · obtain ⟨w0, hw0, hs⟩ := hw
      have h1 := hP.w w0 hw0
      have h2 := API.le_mergeReq_wait hw0 hs
      have h3 := len_le_of_sub hs
      show par.a k < max h.len (API.mergeReq R h)
      have : w0.mass ≤ max h.len (API.mergeReq R h) := by
        simp only [Wait.mass]
        exact max_le_max h3 h2
      omega
  · intro o ho hl hnz
    obtain ⟨w, hw1, hs⟩ := hP.o o ho hl hnz
    by_cases hsub : w.iv.Sub h
    · exact ⟨⟨h, API.mergeReq R h⟩, API.merge_mem_new R h, A2.sub_trans hs hsub⟩
    · exact ⟨w, API.mem_merge_waiting_of_not_sub hw1 hsub, hs⟩

/-! ## 2. Raise -/

/-- **(2) `raise` preserves `WFPre`** (for `b = (par.cfg k).b`). -/
theorem wfPre_raise (par : RegParams) (k : ℕ) (R : Reg) (C : Iv) (hP : WFPre par k R) :
    WFPre par k (R.raise C (par.cfg k).b) := by
  refine ⟨hP.k1, hP.k2, hP.k3, ?_, hP.k5, hP.tag_sched, ?_, hP.cells_disjoint, ?_⟩
  · intro v hv
    rcases (API.mem_raise_waiting R C _ v).mp hv with ⟨u, hu, _, hv'⟩ | ⟨u, hu, _, hv'⟩
    · rw [hv']; exact hP.k4 u hu
    · rw [hv']; exact hP.k4 u hu
  · intro v hv
    rcases (API.mem_raise_waiting R C _ v).mp hv with ⟨u, hu, _, hv'⟩ | ⟨u, hu, _, hv'⟩
    · rw [hv']; exact hP.w u hu
    · subst hv'
      have := a_lt_cfg_b par k
      show par.a k < max u.iv.len (par.cfg k).b
      exact lt_of_lt_of_le this (le_max_right _ _)
  · intro o ho hl hnz
    obtain ⟨w, hw1, hs⟩ := hP.o o ho hl hnz
    by_cases hc : w.iv = C
    · exact ⟨⟨w.iv, (par.cfg k).b⟩, API.raise_mem_of_eq hw1 hc, hs⟩
    · exact ⟨w, API.raise_mem_of_ne hw1 hc, hs⟩

/-! ## 3. G1 -/

theorem mem_dedup (l : List Iv) :
    ∀ (init : List Iv) (x : Iv),
      x ∈ l.foldl (fun acc I => if I ∈ acc then acc else acc ++ [I]) init ↔ x ∈ init ∨ x ∈ l := by
  induction l with
  | nil => intro init x; simp
  | cons a l ih =>
    intro init x
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases ha : a ∈ init
    · simp only [ha, ↓reduceIte]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl h
        · subst h; exact Or.inl ha
        · exact Or.inr h
    · simp only [ha, ↓reduceIte, List.mem_append, List.mem_singleton]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

/-- **(3) G1 preserves `WFPre`** for an admissible oracle. -/
theorem wfPre_g1 (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle) (hP : WFPre par k R)
    (hO : o.Admissible (par.cfg k) R) : WFPre par k (R.g1 (par.cfg k) o.seeds) := by
  have hmem : ∀ w ∈ (R.g1 (par.cfg k) o.seeds).waiting, w ∈ R.waiting ∨
      ∃ s ∈ o.seeds, s.nz = true ∧ w = ⟨s.iv, (par.cfg k).b⟩ := by
    intro w hw
    simp only [Reg.g1, List.mem_append, List.mem_map] at hw
    rcases hw with hw | ⟨I, hI, rfl⟩
    · exact Or.inl hw
    · right
      rw [mem_dedup] at hI
      simp only [List.not_mem_nil, false_or, List.mem_map, List.mem_filter] at hI
      obtain ⟨s, ⟨hs, hnz⟩, rfl⟩ := hI
      exact ⟨s, hs, hnz, rfl⟩
  refine ⟨hP.k1, hP.k2, hP.k3, ?_, hP.k5, hP.tag_sched, ?_, hP.cells_disjoint, ?_⟩
  · intro v hv
    rcases hmem v hv with hv | ⟨s, hs, _, rfl⟩
    · exact hP.k4 v hv
    · exact A2_unionOfCells_noCut R hP.k2 _ (hO.seed_cells s hs)
  · intro v hv
    rcases hmem v hv with hv | ⟨s, _, _, rfl⟩
    · exact hP.w v hv
    · have := a_lt_cfg_b par k
      show par.a k < max s.iv.len (par.cfg k).b
      exact lt_of_lt_of_le this (le_max_right _ _)
  · intro o' ho hl hnz
    simp only [Reg.g1, List.mem_append, List.mem_map] at ho
    rcases ho with ho | ⟨s, hs, rfl⟩
    · obtain ⟨w, hw1, hs⟩ := hP.o o' ho hl hnz
      exact ⟨w, by simp only [Reg.g1, List.mem_append]; exact Or.inl hw1, hs⟩
    · refine ⟨⟨s.iv, (par.cfg k).b⟩, ?_, le_rfl, le_rfl⟩
      simp only [Reg.g1, List.mem_append, List.mem_map]
      right
      refine ⟨s.iv, ?_, rfl⟩
      rw [mem_dedup]
      right
      simp only [List.mem_map, List.mem_filter]
      exact ⟨s, ⟨hs, hnz⟩, rfl⟩

/-! ## Stability gives `wait_disjoint` -/

theorem gap_comm (I J : Iv) : I.gap J = J.gap I := by
  unfold Iv.gap
  rw [max_comm I.lo J.lo, min_comm I.hi J.hi]

theorem withDist_complete (x : Obj) :
    ∀ (ys : List Obj) (d : ℕ) (y : Obj), y ∈ ys → ∃ d', (d', x, y) ∈ Reg.withDist x d ys := by
  intro ys
  induction ys with
  | nil => intro d y hy; simp at hy
  | cons z zs ih =>
    intro d y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨d, by simp [Reg.withDist]⟩
    · obtain ⟨d', hd'⟩ := ih (d + 1) y hy
      exact ⟨d', by simp [Reg.withDist, hd']⟩

theorem allPairs_complete (x y : Obj) :
    ∀ (l : List Obj), [x, y].Sublist l → ∃ d, (d, x, y) ∈ Reg.allPairs l := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons a l ih =>
    intro h
    rcases h with _ | _ | h
    · obtain ⟨d, hd⟩ := ih ‹_›
      exact ⟨d, by simp [Reg.allPairs, hd]⟩
    · rename_i h
      obtain ⟨d, hd⟩ := withDist_complete x l 1 y (h.subset (by simp))
      exact ⟨d, by simp [Reg.allPairs, hd]⟩

theorem foldl_isSome {α β : Type*} (f : Option β → α → Option β) (hf : ∀ b q, (f b q).isSome)
    (l : List α) : ∀ init : Option β, (init.isSome ∨ l ≠ []) → (l.foldl f init).isSome := by
  induction l with
  | nil => intro init h; simpa using h
  | cons q l ih =>
    intro init _
    exact ih _ (Or.inl (hf init q))

/-- If no pair is found, no pair of two (distinct positions of) sorted operational objects with
a waiting one has `gap ≤ sep`. -/
theorem findPair_none_spec (c : StepCfg) (R : Reg) (h : R.findPair c = none) (x y : Obj)
    (hs : [x, y].Sublist (Reg.sortObjs R.ops)) (hw : x.isWait = true ∨ y.isWait = true) :
    c.sep (min x.tag y.tag) < x.iv.gap y.iv := by
  by_contra hlt
  have hle : x.iv.gap y.iv ≤ c.sep (min x.tag y.tag) := not_lt.mp hlt
  obtain ⟨d, hd⟩ := allPairs_complete x y _ hs
  unfold Reg.findPair at h
  simp only [Option.map_eq_none_iff] at h
  have hmem : (d, x, y) ∈ (Reg.allPairs (Reg.sortObjs R.ops)).filter
      (fun q => (q.2.1.isWait || q.2.2.isWait) &&
        decide (q.2.1.iv.gap q.2.2.iv ≤ c.sep (min q.2.1.tag q.2.2.tag))) := by
    rw [List.mem_filter]
    refine ⟨hd, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨hw, hle⟩
  have hsome := foldl_isSome
    (fun (best : Option (ℕ × Obj × Obj)) q => match best with
      | none => some q
      | some r => if Reg.pairLT q r then some q else best)
    (by
      intro b q
      cases b with
      | none => rfl
      | some r => simp only; split <;> rfl)
    ((Reg.allPairs (Reg.sortObjs R.ops)).filter
      (fun q => (q.2.1.isWait || q.2.2.isWait) &&
        decide (q.2.1.iv.gap q.2.2.iv ≤ c.sep (min q.2.1.tag q.2.2.tag))))
    none (Or.inr (List.ne_nil_of_mem hmem))
  exact (Option.isSome_iff_ne_none.mp hsome) h

/-- Stability gives disjointness of the waiting intervals (a pair at gap `0` is never stable). -/
theorem wait_disjoint_of_stable (c : StepCfg) (R : Reg) (hS : R.Stable c) :
    R.waiting.Pairwise (fun w w' => ¬ w.iv.Meets w'.iv) := by
  let Q : Obj → Obj → Prop := fun x y =>
    (x.isWait = true ∨ y.isWait = true) → c.sep (min x.tag y.tag) < x.iv.gap y.iv
  have hsym : ∀ {x y : Obj}, Q x y → Q y x := by
    intro x y hxy hw
    rw [min_comm, gap_comm]
    exact hxy hw.symm
  have hsorted : (Reg.sortObjs R.ops).Pairwise Q := by
    rw [List.pairwise_iff_forall_sublist]
    intro x y hs hw
    exact findPair_none_spec c R hS x y hs hw
  have hops : R.ops.Pairwise Q :=
    ((List.Perm.pairwise_iff hsym (A1Fuel.sortObjs_perm R.ops)).mp hsorted)
  have hw : (R.waiting.map Obj.wait).Pairwise Q :=
    hops.sublist (by unfold Reg.ops; exact List.sublist_append_left _ _)
  rw [List.pairwise_map] at hw
  refine hw.imp ?_
  intro w w' hq hm
  have h0 : (Obj.wait w).iv.gap (Obj.wait w').iv = 0 := A2.gap_eq_zero_of_meets hm
  have := hq (Or.inl rfl)
  rw [h0] at this
  exact Nat.not_lt_zero _ this

/-- `WFPre` plus stability is `WFReg`. -/
theorem wfReg_of_pre_stable (par : RegParams) (k : ℕ) (c : StepCfg) (R : Reg) (hP : WFPre par k R)
    (hS : R.Stable c) : WFReg par k R :=
  ⟨hP.k1, hP.k2, hP.k3, hP.k4, hP.k5, hP.tag_sched, hP.w, wait_disjoint_of_stable c R hS,
    hP.cells_disjoint, hP.o⟩

/-! ## 4. Coalesce -/

theorem obj_noCut (par : RegParams) (k : ℕ) (R : Reg) (hP : WFPre par k R) (x : Obj)
    (hx : x ∈ R.ops) : R.NoCut x.iv := by
  rcases API.mem_ops R x |>.mp hx with ⟨w, hw, rfl⟩ | ⟨P, hP', rfl⟩
  · exact hP.k4 w hw
  · exact A2_core_noCut par R hP.k1 P ((API.mem_exposedCores R P).mp hP').1

theorem obj_wait_sub (R : Reg) (x y : Obj) (hx : x ∈ R.ops) (hy : y ∈ R.ops)
    (hw : x.isWait = true ∨ y.isWait = true) :
    ∃ w ∈ R.waiting, w.iv.Sub (x.iv.hull y.iv) := by
  rcases hw with hw | hw
  · rcases (API.mem_ops R x).mp hx with ⟨w, hw', rfl⟩ | ⟨P, _, rfl⟩
    · exact ⟨w, hw', A1Fuel.Sub_hull_left _ _⟩
    · simp [Obj.isWait] at hw
  · rcases (API.mem_ops R y).mp hy with ⟨w, hw', rfl⟩ | ⟨P, _, rfl⟩
    · exact ⟨w, hw', A1Fuel.Sub_hull_right _ _⟩
    · simp [Obj.isWait] at hw

/-- The merge of the pair found by `findPair` preserves `WFPre`. -/
theorem wfPre_findPair (par : RegParams) (k : ℕ) (R : Reg) (x y : Obj) (hP : WFPre par k R)
    (h : R.findPair (par.cfg k) = some (x, y)) :
    WFPre par k (R.merge (x.iv.hull y.iv)) := by
  obtain ⟨hx, hy⟩ := A1Fuel.findPair_mem _ R x y h
  obtain ⟨_, hw, _⟩ := A1Fuel.findPair_spec _ R x y h
  exact wfPre_merge par k R _ hP
    (A2_hull_noCut R _ _ (obj_noCut par k R hP x hx) (obj_noCut par k R hP y hy))
    (obj_wait_sub R x y hx hy hw)

/-- **(4a) `coalesce` preserves `WFPre`.** -/
theorem wfPre_coalesce (par : RegParams) (k : ℕ) (f : ℕ) :
    ∀ (R R1 : Reg) (evs : List Event), WFPre par k R →
      R.coalesce (par.cfg k) f = some (R1, evs) → WFPre par k R1 := by
  induction f with
  | zero =>
    intro R R1 evs hP h
    unfold Reg.coalesce at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact hP
    · cases h
  | succ f ih =>
    intro R R1 evs hP h
    unfold Reg.coalesce at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact hP
    · rename_i x y hf
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨R2, ev2⟩, h2, h3⟩ := h
      simp only [Prod.mk.injEq] at h3
      rw [← h3.1]
      exact ih _ _ _ (wfPre_findPair par k R x y hP hf) h2

/-- **(4b)** From `WFPre`: `coalesce` with fuel `opCount` succeeds, and gives a stable `WFReg`. -/
theorem coalesce_wf (par : RegParams) (k : ℕ) (R : Reg) (hP : WFPre par k R) :
    ∃ R2 evs, R.coalesce (par.cfg k) R.opCount = some (R2, evs) ∧
      WFReg par k R2 ∧ R2.Stable (par.cfg k) := by
  have hs := A1Fuel.coalesce_fuel (par.cfg k) R R.opCount le_rfl
  obtain ⟨⟨R2, evs⟩, h⟩ := Option.isSome_iff_exists.mp hs
  have hS := A6_coalesce_stable _ _ _ _ _ h
  exact ⟨R2, evs, h, wfReg_of_pre_stable par k _ R2 (wfPre_coalesce par k _ R R2 evs hP h) hS, hS⟩

end PP.A4a
