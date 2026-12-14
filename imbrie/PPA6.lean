import imbrie.PPDefs

/-!
# PPA6: the final pass and the raise (`rule_spec.md` 1.5, "The final pass")

These are statements about the *function* `Reg.round` (and `Reg.coalesce`); they need no
well-formedness hypothesis (they are what makes Theorem K independent of the order chosen).
-/

namespace PP

/-- The candidate of `C` if it passed, else `C` (junk; only used under `CandsPass`). -/
def candIv (c : StepCfg) (R : Reg) (C : Iv) : Iv :=
  match R.cand c C with
  | .ok B => B
  | _ => C

/-- Every eligible object has a candidate that passed (a), (b), (c1) in this register, and every
pair of eligible objects passed (c2). -/
def CandsPass (c : StepCfg) (R : Reg) : Prop :=
  (∀ U ∈ R.eligible c, ∃ B, R.cand c U.iv = .ok B) ∧
  ∀ U ∈ R.eligible c, ∀ U' ∈ R.eligible c, U.iv.lexLT U'.iv = true →
    ¬ ((candIv c R U.iv).gap (candIv c R U'.iv) ≤ c.sep c.a)

namespace A6

open Reg

/-! ### Reusable unfolding lemmas -/

theorem lexLE_trans {x y z : Iv} (h1 : x.lexLE y = true) (h2 : y.lexLE z = true) :
    x.lexLE z = true := by
  simp only [Iv.lexLE, decide_eq_true_eq] at *
  omega

theorem lexLE_total (x y : Iv) : x.lexLE y = true ∨ y.lexLE x = true := by
  simp only [Iv.lexLE, decide_eq_true_eq]
  omega

theorem lexLE_lexLT_false {x y : Iv} (h1 : y.lexLE x = true) (h2 : x.lexLT y = true) : False := by
  simp only [Iv.lexLE, Iv.lexLT, decide_eq_true_eq] at *
  omega

theorem lexLT_irrefl (x : Iv) : x.lexLT x = false := by
  simp [Iv.lexLT]

theorem mem_insertIv (x : Iv) (l : List Iv) (z : Iv) : z ∈ insertIv x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertIv]
  | cons y ys ih =>
    unfold insertIv
    split
    · simp
    · simp only [List.mem_cons, ih]
      tauto

theorem mem_sortIvs (l : List Iv) (z : Iv) : z ∈ sortIvs l ↔ z ∈ l := by
  induction l with
  | nil => simp [sortIvs]
  | cons y ys ih =>
    unfold sortIvs at *
    rw [List.foldr_cons, mem_insertIv, ih]
    simp

theorem insertIv_sorted (x : Iv) (l : List Iv) (hl : l.Pairwise (fun a b => a.lexLE b = true)) :
    (insertIv x l).Pairwise (fun a b => a.lexLE b = true) := by
  induction l with
  | nil => simp [insertIv]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hl
    unfold insertIv
    split
    · rename_i hxy
      rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr hl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact lexLE_trans hxy (hl.1 z hz)
    · rename_i hxy
      rw [List.pairwise_cons]
      refine ⟨?_, ih hl.2⟩
      intro z hz
      rw [mem_insertIv] at hz
      rcases hz with rfl | hz
      · rcases lexLE_total y z with h | h
        · exact h
        · exact absurd h hxy
      · exact hl.1 z hz

/-- `sortIvs` is sorted in endpoint order. -/
theorem sortIvs_sorted (l : List Iv) : (sortIvs l).Pairwise (fun a b => a.lexLE b = true) := by
  induction l with
  | nil => simp [sortIvs]
  | cons y ys ih =>
    unfold sortIvs at *
    rw [List.foldr_cons]
    exact insertIv_sorted y _ ih

/-- The waiting object looked up by interval has that interval. -/
theorem waitOf_iv (R : Reg) (I : Iv) : (R.waitOf I).iv = I := by
  unfold Reg.waitOf
  cases hf : R.waiting.find? (fun w => decide (w.iv = I)) with
  | none => simp
  | some w =>
    have := List.find?_some hf
    simpa using this

/-- The intervals of the eligible list are the sorted intervals of the light waiting objects. -/
theorem eligible_iv (c : StepCfg) (R : Reg) :
    (R.eligible c).map Wait.iv =
      sortIvs ((R.waiting.filter (fun w => decide (w.mass ≤ c.a))).map Wait.iv) := by
  unfold Reg.eligible
  simp [List.map_map, Function.comp_def, waitOf_iv]

/-- The eligible list is sorted in endpoint order. -/
theorem eligible_sorted (c : StepCfg) (R : Reg) :
    (R.eligible c).Pairwise (fun U U' => U.iv.lexLE U'.iv = true) := by
  rw [← List.pairwise_map (R := fun a b : Iv => a.lexLE b = true) (f := Wait.iv), eligible_iv]
  exact sortIvs_sorted _

/-- A member of the eligible list is (by interval) a waiting object of mass `≤ a`. -/
theorem eligible_mem (c : StepCfg) (R : Reg) (U : Wait) (hU : U ∈ R.eligible c) :
    ∃ w ∈ R.waiting, w.iv = U.iv ∧ w.mass ≤ c.a := by
  have h1 : U.iv ∈ (R.eligible c).map Wait.iv := List.mem_map_of_mem hU
  rw [eligible_iv, mem_sortIvs] at h1
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at h1
  obtain ⟨w, ⟨hw, hm⟩, hiv⟩ := h1
  exact ⟨w, hw, hiv, hm⟩

/-- Order-then-property: in a list sorted by `lexLE` on intervals, a property that holds for each
ordered pair holds for each `lexLT`-ordered pair. -/
theorem pairwise_of_lexLT (l : List Wait) (P : Wait → Wait → Prop)
    (hs : l.Pairwise (fun U U' => U.iv.lexLE U'.iv = true)) (hp : l.Pairwise P) :
    ∀ U ∈ l, ∀ U' ∈ l, U.iv.lexLT U'.iv = true → P U U' := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hs hp
    intro U hU U' hU' hlt
    rw [List.mem_cons] at hU hU'
    rcases hU with rfl | hU <;> rcases hU' with rfl | hU'
    · simp [lexLT_irrefl] at hlt
    · exact hp.1 U' hU'
    · exact (lexLE_lexLT_false (hs.1 U hU) hlt).elim
    · exact ih hs.2 hp.2 U hU U' hU' hlt

/-- `scanC` returning `allOk`: the candidates are those of the remaining objects, all passed. -/
theorem scanC_allOk (c : StepCfg) (R : Reg) (Us : List Wait) :
    ∀ (acc cs : List (Iv × Iv)), scanC c R Us acc = .allOk cs →
      cs = acc.reverse ++ Us.map (fun U => (U.iv, candIv c R U.iv)) ∧
      ∀ U ∈ Us, ∃ B, R.cand c U.iv = .ok B := by
  induction Us with
  | nil =>
    intro acc cs h
    simp only [scanC, ScanOut.allOk.injEq] at h
    subst h
    simp
  | cons U Us ih =>
    intro acc cs h
    simp only [scanC] at h
    cases hc : R.cand c U.iv with
    | ok B =>
      rw [hc] at h
      obtain ⟨h1, h2⟩ := ih _ _ h
      have hB : candIv c R U.iv = B := by simp [candIv, hc]
      refine ⟨?_, ?_⟩
      · rw [h1]; simp [hB]
      · intro V hV
        rcases List.mem_cons.mp hV with rfl | hV
        · exact ⟨B, hc⟩
        · exact h2 V hV
    | stopA U' => rw [hc] at h; cases h
    | stopB P => rw [hc] at h; cases h
    | stopC1 U' => rw [hc] at h; cases h
    | stuck => rw [hc] at h; cases h

/-- `scanC` returning `stop`: the register is a merge of the register. -/
theorem scanC_stop (c : StepCfg) (R : Reg) (Us : List Wait) :
    ∀ (acc : List (Iv × Iv)) (R' : Reg) (ev : Event), scanC c R Us acc = .stop R' ev →
      ∃ h, R' = R.merge h ∧ ev.isStop = true := by
  induction Us with
  | nil => intro acc R' ev h; simp [scanC] at h
  | cons U Us ih =>
    intro acc R' ev h
    simp only [scanC] at h
    cases hc : R.cand c U.iv with
    | ok B => rw [hc] at h; exact ih _ _ _ h
    | stopA U' =>
      rw [hc] at h
      simp only [ScanOut.stop.injEq] at h
      exact ⟨_, h.1.symm, by rw [← h.2]; rfl⟩
    | stopB P =>
      rw [hc] at h
      simp only [ScanOut.stop.injEq] at h
      exact ⟨_, h.1.symm, by rw [← h.2]; rfl⟩
    | stopC1 U' =>
      rw [hc] at h
      simp only [ScanOut.stop.injEq] at h
      exact ⟨_, h.1.symm, by rw [← h.2]; rfl⟩
    | stuck => rw [hc] at h; cases h

/-- `pairStop = none`: no pair of candidates, in list order, is at gap `≤ sep a`. -/
theorem pairStop_none (c : StepCfg) (l : List (Iv × Iv)) (h : pairStop c l = none) :
    l.Pairwise (fun q q' => ¬ (q.2.gap q'.2 ≤ c.sep c.a)) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons q rest ih =>
    obtain ⟨C, B⟩ := q
    unfold pairStop at h
    split at h
    · cases h
    · rename_i hf
      rw [List.find?_eq_none] at hf
      rw [List.pairwise_cons]
      refine ⟨?_, ih h⟩
      intro q' hq'
      simpa using hf q' hq'

/-- The `rfl` facts: `merge` and `raise` change only `waiting`. -/
theorem merge_fields (R : Reg) (h : Iv) :
    (R.merge h).cores = R.cores ∧ (R.merge h).cells = R.cells ∧ (R.merge h).origins = R.origins :=
  ⟨rfl, rfl, rfl⟩

theorem raise_fields (R : Reg) (C : Iv) (b : ℕ) :
    (R.raise C b).cores = R.cores ∧ (R.raise C b).cells = R.cells ∧
      (R.raise C b).origins = R.origins :=
  ⟨rfl, rfl, rfl⟩

/-- **`round`, the done cases**: either nothing is eligible and nothing happens, or every phase
passed and the commit was done. -/
theorem round_done_cases (c : StepCfg) (o : Oracle) (R R' : Reg) (evs : List Event)
    (h : R.round c o = .done R' evs) :
    (R.eligible c = [] ∧ R' = R ∧ evs = []) ∨
    (∃ cs, scanC c R (R.eligible c) [] = .allOk cs ∧ pairStop c cs = none ∧
      cs.find? (fun q => !o.gate q.1 q.2) = none ∧
      R' = (commitAll c o R cs).1 ∧ evs = cs.map (fun q => Event.birth q.1 q.2 (o.guard q.2))) := by
  unfold Reg.round at h
  simp only at h
  split at h
  · rename_i hE
    simp only [List.isEmpty_iff] at hE
    cases h
    exact Or.inl ⟨hE, rfl, rfl⟩
  · split at h
    · cases h
    · cases h
    · rename_i cs hs
      split at h
      · cases h
      · rename_i hp
        split at h
        · cases h
        · rename_i hf
          simp only [RoundOut.done.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact Or.inr ⟨cs, hs, hp, hf, rfl, rfl⟩

/-- **`round`, the next cases**: a stop in phase C, a stop (c2) in phase P, or a raise in phase G. -/
theorem round_next_cases (c : StepCfg) (o : Oracle) (R R' : Reg) (ev : Event)
    (h : R.round c o = .next R' ev) :
    (scanC c R (R.eligible c) [] = .stop R' ev) ∨
    (∃ cs C C', scanC c R (R.eligible c) [] = .allOk cs ∧ pairStop c cs = some (C, C') ∧
      R' = R.merge (C.hull C') ∧
      ev = Event.stopC2 (.wait (R.waitOf C)) (.wait (R.waitOf C'))) ∨
    (∃ cs q, scanC c R (R.eligible c) [] = .allOk cs ∧ pairStop c cs = none ∧
      cs.find? (fun q => !o.gate q.1 q.2) = some q ∧
      R' = R.raise q.1 c.b ∧ ev = Event.raise q.1) := by
  unfold Reg.round at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i R2 ev2 hs
      simp only [RoundOut.next.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl hs
    · rename_i cs hs
      split at h
      · rename_i C C' hp
        simp only [RoundOut.next.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr (Or.inl ⟨cs, C, C', hs, hp, rfl, rfl⟩)
      · rename_i hp
        split at h
        · rename_i q hf
          simp only [RoundOut.next.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact Or.inr (Or.inr ⟨cs, q, hs, hp, hf, rfl, rfl⟩)
        · cases h

/-- From `scanC … = allOk cs` and `pairStop = none`: `CandsPass`, and `cs` is the list of
candidates of the eligible objects. -/
theorem allOk_facts (c : StepCfg) (R : Reg) (cs : List (Iv × Iv))
    (hs : scanC c R (R.eligible c) [] = .allOk cs) (hp : pairStop c cs = none) :
    cs = (R.eligible c).map (fun U => (U.iv, candIv c R U.iv)) ∧ CandsPass c R := by
  obtain ⟨h1, h2⟩ := scanC_allOk c R _ [] cs hs
  simp only [List.reverse_nil, List.nil_append] at h1
  refine ⟨h1, h2, ?_⟩
  have h3 := pairStop_none c cs hp
  rw [h1, List.pairwise_map] at h3
  exact pairwise_of_lexLT _ _ (eligible_sorted c R) h3

/-- **`coalesce`, stability**: the register returned by `coalesce` has no pair left. -/
theorem A6_coalesce_stable_aux (c : StepCfg) (f : ℕ) :
    ∀ (R R1 : Reg) (evs : List Event),
      R.coalesce c f = some (R1, evs) → R1.findPair c = none := by
  induction f with
  | zero =>
    intro R R1 evs h
    unfold Reg.coalesce at h
    split at h
    · rename_i hf
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact hf
    · cases h
  | succ f ih =>
    intro R R1 evs h
    unfold Reg.coalesce at h
    split at h
    · rename_i hf
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact hf
    · rename_i x y hf
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨R2, ev2⟩, h2, h3⟩ := h
      simp only [Prod.mk.injEq] at h3
      rw [← h3.1]
      exact ih _ _ _ h2

/-- **`round`, the raise case** (the content of `A6_raise`). -/
theorem round_raise (c : StepCfg) (o : Oracle) (R R' : Reg) (C : Iv)
    (h : R.round c o = .next R' (.raise C)) :
    CandsPass c R ∧ (∃ U ∈ R.eligible c, U.iv = C ∧ o.gate C (candIv c R C) = false) ∧
    (∀ U ∈ R.eligible c, U.iv.lexLT C = true → o.gate U.iv (candIv c R U.iv) = true) ∧
    R' = R.raise C c.b := by
  rcases round_next_cases c o R R' _ h with hs | ⟨cs, C1, C2, _, _, _, hev⟩ |
    ⟨cs, q, hs, hp, hf, hR, hev⟩
  · exfalso
    obtain ⟨_, _, h3⟩ := scanC_stop c R _ [] R' _ hs
    simp [Event.isStop] at h3
  · cases hev
  · simp only [Event.raise.injEq] at hev
    subst hev
    obtain ⟨h1, h2⟩ := allOk_facts c R cs hs hp
    rw [h1, List.find?_map] at hf
    obtain ⟨U0, hU0, hq⟩ := Option.map_eq_some_iff.mp hf
    have hq1 : q.1 = U0.iv := by rw [← hq]
    have hq2 : q.2 = candIv c R U0.iv := by rw [← hq]
    rw [List.find?_eq_some_iff_append] at hU0
    obtain ⟨hg0, l1, l2, hsplit, hl1⟩ := hU0
    have hmem : ∀ U, U ∈ R.eligible c ↔ U ∈ l1 ∨ U = U0 ∨ U ∈ l2 := by
      intro U; rw [hsplit]; simp
    have hsorted := eligible_sorted c R
    rw [hsplit, List.pairwise_append, List.pairwise_cons] at hsorted
    refine ⟨h2, ⟨U0, (hmem U0).2 (Or.inr (Or.inl rfl)), hq1.symm, ?_⟩, ?_, ?_⟩
    · simp only [Function.comp_apply, Bool.not_eq_true'] at hg0
      simpa [hq1] using hg0
    · intro U hU hlt
      rw [hq1] at hlt
      rcases (hmem U).1 hU with h3 | h3 | h3
      · have := hl1 U h3
        simpa using this
      · subst h3; simp [lexLT_irrefl] at hlt
      · exact (lexLE_lexLT_false (hsorted.2.1.1 U h3) hlt).elim
    · rw [hR, hq1]

end A6

/-- **A6 (G2 gives a stable register)**: the register that `coalesce` returns is stable. -/
theorem A6_coalesce_stable (c : StepCfg) (f : ℕ) (R R1 : Reg) (evs : List Event)
    (h : R.coalesce c f = some (R1, evs)) : R1.Stable c :=
  A6.A6_coalesce_stable_aux c f R R1 evs h

/-- **A6 at a commit**: in the register of the round (the one G2 just left stable), every
eligible object has a candidate that passed (a), (b), (c1), every pair passed (c2), and every gate
passed; the commit is of exactly these candidates, in endpoint order. -/
theorem A6_commit (c : StepCfg) (o : Oracle) (R R' : Reg) (evs : List Event)
    (h : R.round c o = .done R' evs) :
    CandsPass c R ∧ (∀ U ∈ R.eligible c, o.gate U.iv (candIv c R U.iv) = true) ∧
    evs = (R.eligible c).map (fun U => Event.birth U.iv (candIv c R U.iv) (o.guard (candIv c R U.iv))) := by
  rcases A6.round_done_cases c o R R' evs h with ⟨hE, _, rfl⟩ | ⟨cs, hs, hp, hf, _, rfl⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp [CandsPass, hE]
    · simp [hE]
    · simp [hE]
  · obtain ⟨h1, h2⟩ := A6.allOk_facts c R cs hs hp
    refine ⟨h2, ?_, ?_⟩
    · intro U hU
      rw [List.find?_eq_none] at hf
      have := hf (U.iv, candIv c R U.iv) (by rw [h1]; exact List.mem_map_of_mem hU)
      simpa using this
    · rw [h1]
      simp [List.map_map, Function.comp_def]

/-- **A6 at a raise**: in the register of that moment, every eligible object has a candidate that
passed (a), (b), (c1), every pair passed (c2); the raised object `C` is the first eligible one (in
endpoint order) whose gate fails; the only change is `ν_C := b`. -/
theorem A6_raise (c : StepCfg) (o : Oracle) (R R' : Reg) (C : Iv)
    (h : R.round c o = .next R' (.raise C)) :
    CandsPass c R ∧ (∃ U ∈ R.eligible c, U.iv = C ∧ o.gate C (candIv c R C) = false) ∧
    (∀ U ∈ R.eligible c, U.iv.lexLT C = true → o.gate U.iv (candIv c R U.iv) = true) ∧
    R' = R.raise C c.b := by
  exact A6.round_raise c o R R' C h

/-- **A6 (a stop returns to G2 with the candidates discarded)**: a stop is a `Merge` of the two
named objects and changes nothing else (cells, cores, origins). -/
theorem A6_stop_only_merge (c : StepCfg) (o : Oracle) (R R' : Reg) (ev : Event)
    (h : R.round c o = .next R' ev) :
    R'.cores = R.cores ∧ R'.cells = R.cells ∧ R'.origins = R.origins := by
  rcases A6.round_next_cases c o R R' ev h with hs | ⟨cs, C1, C2, _, _, hR, _⟩ |
    ⟨cs, q, _, _, _, hR, _⟩
  · obtain ⟨_, hR, _⟩ := A6.scanC_stop c R _ [] R' ev hs
    rw [hR]
    exact A6.merge_fields R _
  · rw [hR]
    exact A6.merge_fields R _
  · rw [hR]
    exact A6.raise_fields R _ _

end PP
