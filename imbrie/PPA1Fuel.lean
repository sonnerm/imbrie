import imbrie.PPDefs
import imbrie.PPAPI

/-!
# PPA1Fuel: fuel lemmas for `Reg.coalesce`

* `coalesce_fuel`: `coalesce` with fuel `≥ opCount` never runs out (no hypothesis on the register);
* `coalesce_events`: bookkeeping of the mergers (each is a `stable` merger lowering `opCount`).
-/

namespace PP.A1Fuel

open Reg

/-! ## Generic facts -/

theorem foldl_some_mem {α : Type*} (f : Option α → α → Option α)
    (hf : ∀ b q, f b q = some q ∨ f b q = b) (l : List α) :
    ∀ (init : Option α) (r : α), l.foldl f init = some r → r ∈ l ∨ init = some r := by
  induction l with
  | nil => intro init r h; exact Or.inr h
  | cons q l ih =>
    intro init r h
    simp only [List.foldl_cons] at h
    rcases ih _ r h with h1 | h1
    · exact Or.inl (List.mem_cons_of_mem _ h1)
    · rcases hf init q with h2 | h2
      · rw [h2] at h1
        cases h1
        exact Or.inl List.mem_cons_self
      · rw [h2] at h1; exact Or.inr h1

theorem Sub_hull_left (I J : Iv) : I.Sub (I.hull J) := by
  simp only [Iv.Sub, Iv.hull]; omega

theorem Sub_hull_right (I J : Iv) : J.Sub (I.hull J) := by
  simp only [Iv.Sub, Iv.hull]; omega

/-! ## Sorting is a permutation -/

theorem insertObj_perm (x : Obj) (l : List Obj) : (insertObj x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertObj
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem sortObjs_perm (l : List Obj) : (sortObjs l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    unfold sortObjs at *
    simp only [List.foldr_cons]
    exact (insertObj_perm x _).trans (List.Perm.cons x ih)

/-! ## Pairs -/

theorem withDist_sublist (x : Obj) (ys : List Obj) :
    ∀ (d : ℕ) (q : ℕ × Obj × Obj), q ∈ withDist x d ys → [q.2.1, q.2.2].Sublist (x :: ys) := by
  induction ys with
  | nil => intro d q h; simp [withDist] at h
  | cons y ys ih =>
    intro d q h
    simp only [withDist, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
    · have := ih (d + 1) q h
      exact this.trans (List.Sublist.cons_cons x (List.sublist_cons_self y ys))

theorem allPairs_sublist (l : List Obj) :
    ∀ q ∈ allPairs l, [q.2.1, q.2.2].Sublist l := by
  induction l with
  | nil => intro q h; simp [allPairs] at h
  | cons x xs ih =>
    intro q h
    simp only [allPairs, List.mem_append] at h
    rcases h with h | h
    · exact withDist_sublist x xs 1 q h
    · exact (ih q h).cons x

/-! ## The pair found by `findPair` -/

/-- What `findPair` guarantees: two members at distinct positions of the sorted list of operational
objects (as a sublist `[x, y]`), at least one waiting, and the gap test. -/
theorem findPair_spec (c : StepCfg) (R : Reg) (x y : Obj) (h : R.findPair c = some (x, y)) :
    [x, y].Sublist (sortObjs R.ops) ∧ (x.isWait = true ∨ y.isWait = true) ∧
      x.iv.gap y.iv ≤ c.sep (min x.tag y.tag) := by
  unfold Reg.findPair at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨q, hq, hq1, hq2⟩ := h
  have hmem := foldl_some_mem _ (by
    intro b q'
    cases b with
    | none => exact Or.inl rfl
    | some r =>
      simp only
      split
      · exact Or.inl rfl
      · exact Or.inr rfl) _ none q hq
  rcases hmem with hmem | hmem
  · rw [List.mem_filter] at hmem
    obtain ⟨hmem, hp⟩ := hmem
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
    subst hq1 hq2
    exact ⟨allPairs_sublist _ q hmem, hp.1, hp.2⟩
  · cases hmem

theorem findPair_mem (c : StepCfg) (R : Reg) (x y : Obj) (h : R.findPair c = some (x, y)) :
    x ∈ R.ops ∧ y ∈ R.ops := by
  obtain ⟨hs, -⟩ := findPair_spec c R x y h
  have hp := sortObjs_perm R.ops
  exact ⟨hp.mem_iff.mp (hs.subset (by simp)), hp.mem_iff.mp (hs.subset (by simp))⟩

/-! ## `opCount` strictly decreases at a G2 merger -/

theorem length_ops_filter (R : Reg) (h : Iv) :
    (R.ops.filter (fun o => decide (o.iv.Sub h))).length =
      (R.waiting.filter (fun w => decide (w.iv.Sub h))).length +
      (R.exposedCores.filter (fun P => decide (P.iv.Sub h))).length := by
  simp only [Reg.ops, List.filter_append, List.filter_map, Function.comp_def, List.length_append,
    List.length_map]
  rfl

theorem opCount_findPair_lt (c : StepCfg) (R : Reg) (x y : Obj) (h : R.findPair c = some (x, y)) :
    (R.merge (x.iv.hull y.iv)).opCount < R.opCount := by
  obtain ⟨hs, -⟩ := findPair_spec c R x y h
  have hp := sortObjs_perm R.ops
  have hf : ([x, y].filter (fun o => decide (o.iv.Sub (x.iv.hull y.iv)))).Sublist
      ((sortObjs R.ops).filter (fun o => decide (o.iv.Sub (x.iv.hull y.iv)))) := hs.filter _
  have hxy : [x, y].filter (fun o => decide (o.iv.Sub (x.iv.hull y.iv))) = [x, y] := by
    simp [Sub_hull_left, Sub_hull_right]
  rw [hxy] at hf
  have h2 := hf.length_le
  have h3 := (hp.filter (fun o => decide (o.iv.Sub (x.iv.hull y.iv)))).length_eq
  rw [API.opCount_merge_eq, API.opCount_split R (x.iv.hull y.iv)]
  have hlen := length_ops_filter R (x.iv.hull y.iv)
  simp only [List.length_cons, List.length_nil] at h2
  omega

/-! ## `coalesce` -/

theorem coalesce_fuel (c : StepCfg) (R : Reg) (f : ℕ) (hf : R.opCount ≤ f) :
    (R.coalesce c f).isSome = true := by
  induction f generalizing R with
  | zero =>
    rcases hfp : R.findPair c with _ | ⟨x1, x2⟩
    · simp [Reg.coalesce, hfp]
    · have := opCount_findPair_lt c R x1 x2 hfp
      omega
  | succ f ih =>
    rcases hfp : R.findPair c with _ | ⟨x1, x2⟩
    · simp [Reg.coalesce, hfp]
    · have := opCount_findPair_lt c R x1 x2 hfp
      have := ih (R.merge (x1.iv.hull x2.iv)) (by omega)
      simp only [Reg.coalesce, hfp]
      cases hc : (R.merge (x1.iv.hull x2.iv)).coalesce c f with
      | none => rw [hc] at this; simp at this
      | some p => simp

/-- Bookkeeping: each event is a `stable` merger and lowers `opCount` by one (at least). -/
theorem coalesce_events (c : StepCfg) (f : ℕ) :
    ∀ (R R1 : Reg) (evs : List Event), R.coalesce c f = some (R1, evs) →
      R1.opCount + evs.length ≤ R.opCount ∧ ∀ e ∈ evs, ∃ x y, e = Event.stable x y := by
  induction f with
  | zero =>
    intro R R1 evs h
    rcases hfp : R.findPair c with _ | ⟨x1, x2⟩
    · simp only [Reg.coalesce, hfp, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    · simp [Reg.coalesce, hfp] at h
  | succ f ih =>
    intro R R1 evs h
    rcases hfp : R.findPair c with _ | ⟨x1, x2⟩
    · simp only [Reg.coalesce, hfp, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    · simp only [Reg.coalesce, hfp, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨R2, ev2⟩, h2, rfl, rfl⟩ := h
      obtain ⟨ha, hb⟩ := ih _ _ _ h2
      have := opCount_findPair_lt c R x1 x2 hfp
      refine ⟨by simp only [List.length_cons]; omega, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨x1, x2, rfl⟩
      · exact hb e he

end PP.A1Fuel
