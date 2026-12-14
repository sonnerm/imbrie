import imbrie.PPDefs
import imbrie.PPA4a

/-!
# PPA4c: seven fields of `A4_round_done` (`rule_spec.md` 3.a.1, 3.a.4, 1.5 G6)

At a commit the register is `R' = (commitAll c o R cs).1` for `cs = (R.eligible c).map …`.

Part 1: closed description of the commit fold (`waiting`, `cores`, `origins`).
Part 2: the closure loop at an `ok B` exit: `B` is farther than the absorption threshold from
every other waiting interval and from every core not inside `B`.
Part 3: the seven fields `k1 k4 k5 tag_sched w wait_disjoint o` at clock `k + 1`.
-/

namespace PP.A4c

open PP Reg

/-! ## 1. The commit fold -/

/-- `waiting` after the commit: the waiting objects whose interval is not a committed `C`. -/
theorem commitAll_waiting (c : StepCfg) (o : Oracle) (cs : List (Iv × Iv)) :
    ∀ R : Reg, (commitAll c o R cs).1.waiting =
      R.waiting.filter (fun w => cs.all (fun q => decide (w.iv ≠ q.1))) := by
  induction cs with
  | nil => intro R; simp [commitAll]
  | cons q cs ih =>
    intro R
    show (commitAll c o (commitOne c R q.1 q.2 (o.guard q.2)) cs).1.waiting = _
    rw [ih]
    simp only [commitOne, List.filter_filter, List.all_cons]
    congr 1
    funext w
    simp [Bool.and_comm]

/-- `waiting` after the commit, membership form. -/
theorem mem_commitAll_waiting (c : StepCfg) (o : Oracle) (R : Reg) (cs : List (Iv × Iv))
    (w : Wait) :
    w ∈ (commitAll c o R cs).1.waiting ↔ w ∈ R.waiting ∧ ∀ q ∈ cs, w.iv ≠ q.1 := by
  rw [commitAll_waiting, List.mem_filter]
  simp

/-- `origins` after the commit: an origin whose interval is inside a committed `C` is retired. -/
theorem commitAll_origins (c : StepCfg) (o : Oracle) (cs : List (Iv × Iv)) :
    ∀ R : Reg, (commitAll c o R cs).1.origins =
      R.origins.map (fun x => if cs.any (fun q => decide (x.iv.Sub q.1))
        then { x with live := false } else x) := by
  induction cs with
  | nil => intro R; simp [commitAll]
  | cons q cs ih =>
    intro R
    show (commitAll c o (commitOne c R q.1 q.2 (o.guard q.2)) cs).1.origins = _
    rw [ih]
    simp only [commitOne, List.map_map, List.any_cons]
    congr 1
    funext x
    by_cases h1 : x.iv.Sub q.1
    · simp [h1]
    · by_cases h2 : cs.any (fun q => decide (x.iv.Sub q.1)) = true
      · simp [h1, h2]
      · simp only [Bool.not_eq_true] at h2
        simp [h1, h2]

/-- `cores` after the commit: the old cores not inside any committed `B`, then the new cores
`⟨B, a, S_B⟩` in order.  The new core of an earlier `B` would be removed by a later `B'` with
`B ⊆ B'` (`commitOne` filters the accumulated cores), hence the hypothesis. -/
theorem commitAll_cores (c : StepCfg) (o : Oracle) (cs : List (Iv × Iv))
    (hnn : cs.Pairwise (fun q q' => ¬ q.2.Sub q'.2)) :
    ∀ R : Reg, (commitAll c o R cs).1.cores =
      R.cores.filter (fun P => cs.all (fun q => !decide (P.iv.Sub q.2))) ++
        cs.map (fun q => (⟨q.2, c.a, o.guard q.2⟩ : Core)) := by
  induction cs with
  | nil => intro R; simp [commitAll]
  | cons q cs ih =>
    intro R
    rw [List.pairwise_cons] at hnn
    show (commitAll c o (commitOne c R q.1 q.2 (o.guard q.2)) cs).1.cores = _
    rw [ih hnn.2]
    simp only [commitOne, List.filter_append, List.filter_filter, List.all_cons, List.map_cons]
    have hnew : List.filter (fun P => cs.all (fun q' => !decide (P.iv.Sub q'.2)))
        [(⟨q.2, c.a, o.guard q.2⟩ : Core)] = [⟨q.2, c.a, o.guard q.2⟩] := by
      have : cs.all (fun q' => !decide (q.2.Sub q'.2)) = true := by
        rw [List.all_eq_true]
        intro q' hq'
        simpa using hnn.1 q' hq'
      simp [this]
    rw [hnew]
    simp only [List.append_assoc, List.singleton_append]
    congr 2
    funext P
    simp [Bool.and_comm]

/-- `cores` after the commit, membership form. -/
theorem mem_commitAll_cores (c : StepCfg) (o : Oracle) (R : Reg) (cs : List (Iv × Iv))
    (hnn : cs.Pairwise (fun q q' => ¬ q.2.Sub q'.2)) (P : Core) :
    P ∈ (commitAll c o R cs).1.cores ↔
      (P ∈ R.cores ∧ ∀ q ∈ cs, ¬ P.iv.Sub q.2) ∨
      ∃ q ∈ cs, P = ⟨q.2, c.a, o.guard q.2⟩ := by
  rw [commitAll_cores c o cs hnn R, List.mem_append, List.mem_filter, List.mem_map]
  simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, hq, rfl⟩
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, hq, rfl⟩

/-- The commit is a commit of `cs`: the candidates of the eligible objects in endpoint order,
pairwise farther than `sep a`.  (If nothing is eligible, `cs = []` and `R' = R`.) -/
theorem done_cs (c : StepCfg) (o : Oracle) (R R' : Reg) (evs : List Event)
    (h : R.round c o = .done R' evs) :
    ∃ cs : List (Iv × Iv), cs = (R.eligible c).map (fun U => (U.iv, candIv c R U.iv)) ∧
      cs.Pairwise (fun q q' => ¬ q.2.gap q'.2 ≤ c.sep c.a) ∧ R' = (commitAll c o R cs).1 := by
  rcases A6.round_done_cases c o R R' evs h with ⟨hE, rfl, _⟩ | ⟨cs, hs, hp, _, rfl, _⟩
  · exact ⟨[], by simp [hE], List.Pairwise.nil, by simp [commitAll]⟩
  · exact ⟨cs, (A6.allOk_facts c R cs hs hp).1, A6.pairStop_none c cs hp, rfl⟩

/-- Two candidates at gap `> sep a ≥ 0` do not meet, so neither is inside the other. -/
theorem not_sub_of_gap {B B' : Iv} {n : ℕ} (h : n < B.gap B') : ¬ B.Sub B' := by
  intro hs
  have hm : B.Meets B' := by
    have := B.le
    obtain ⟨h1, h2⟩ := hs
    exact ⟨by omega, by omega⟩
  rw [A2.gap_eq_zero_of_meets hm] at h
  omega

/-- The candidates are pairwise not inside one another. -/
theorem pairwise_not_sub (c : StepCfg) (cs : List (Iv × Iv))
    (hp : cs.Pairwise (fun q q' => ¬ q.2.gap q'.2 ≤ c.sep c.a)) :
    cs.Pairwise (fun q q' => ¬ q.2.Sub q'.2) := by
  refine hp.imp ?_
  intro q q' h
  exact not_sub_of_gap (n := c.sep c.a) (by omega)

/-! ## 2. The closure loop at an `ok` exit -/

theorem firstCore_foldl_some (l : List Core) :
    ∀ Q : Core, ∃ Q', l.foldl (fun best P => match best with
        | none => some P
        | some Q => if P.iv.lexLT Q.iv then some P else best) (some Q) = some Q' := by
  induction l with
  | nil => intro Q; exact ⟨Q, rfl⟩
  | cons P l ih =>
    intro Q
    simp only [List.foldl_cons]
    split_ifs
    · exact ih P
    · exact ih Q

theorem firstCore_eq_none {l : List Core} (h : Reg.firstCore l = none) : l = [] := by
  cases l with
  | nil => rfl
  | cons P l =>
    exfalso
    unfold Reg.firstCore at h
    simp only [List.foldl_cons] at h
    obtain ⟨Q', hQ'⟩ := firstCore_foldl_some l P
    have h2 := hQ'.symm.trans h
    exact absurd h2 (by simp)

/-- **Loop invariant at an `ok` exit**: `B'` is farther than `sep a` from every `others`
interval, and farther than `sep t_P` from every core `P` not inside `B'`. -/
theorem loop_far (c : StepCfg) (R : Reg) (others : List Iv) (B0 : Iv) :
    ∀ (f : ℕ) (B : Iv) (ll lr : Option Core) (B' : Iv),
      R.closureLoop c others B0 f B ll lr = .ok B' →
      (∀ u ∈ others, c.sep c.a < B'.gap u) ∧
      (∀ P ∈ R.cores, ¬ P.iv.Sub B' → c.sep P.tag < B'.gap P.iv) := by
  intro f
  induction f with
  | zero =>
    intro B ll lr B' h
    unfold Reg.closureLoop at h
    split at h
    · cases h
    · split at h
      · dsimp only at h
        split at h <;> cases h
      · split at h
        · split at h <;> first | cases h | omega
        · rename_i hfc
          split at h
          · cases h
          · rename_i hfind
            cases h
            refine ⟨fun u hu => ?_, fun P hP hn => ?_⟩
            · have := List.find?_eq_none.mp hfind u hu
              simpa using this
            · have h0 := firstCore_eq_none hfc
              have := List.filter_eq_nil_iff.mp h0 P hP
              simpa [hn] using this
  | succ f ih =>
    intro B ll lr B' h
    unfold Reg.closureLoop at h
    split at h
    · cases h
    · split at h
      · dsimp only at h
        split at h <;> cases h
      · split at h
        · exact ih _ _ _ _ h
        · rename_i hfc
          split at h
          · cases h
          · rename_i hfind
            cases h
            refine ⟨fun u hu => ?_, fun P hP hn => ?_⟩
            · have := List.find?_eq_none.mp hfind u hu
              simpa using this
            · have h0 := firstCore_eq_none hfc
              have := List.filter_eq_nil_iff.mp h0 P hP
              simpa [hn] using this

/-- The candidate of `C` at an `ok B`: `B` is farther than `sep a` from every other waiting
interval and farther than `sep t_P` from every core `P` not inside `B`. -/
theorem cand_far (c : StepCfg) (R : Reg) (C B : Iv) (h : R.cand c C = .ok B) :
    (∀ w ∈ R.waiting, w.iv ≠ C → c.sep c.a < B.gap w.iv) ∧
    (∀ P ∈ R.cores, ¬ P.iv.Sub B → c.sep P.tag < B.gap P.iv) := by
  unfold Reg.cand at h
  dsimp only at h
  obtain ⟨h1, h2⟩ := loop_far c R _ _ _ _ _ _ _ h
  refine ⟨fun w hw hne => h1 w.iv ?_, h2⟩
  rw [A6.mem_sortIvs]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨w, ⟨hw, hne⟩, rfl⟩

/-! ## 3. Facts about the commit used by the fields -/

/-- Everything the seven fields need about the commit. -/
theorem commit_facts (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle)
    (R' : Reg) (evs : List Event) (h : R.round (par.cfg k) o = .done R' evs) :
    ∃ cs : List (Iv × Iv), R' = (commitAll (par.cfg k) o R cs).1 ∧
      cs.Pairwise (fun q q' => ¬ q.2.gap q'.2 ≤ (par.cfg k).sep (par.cfg k).a) ∧
      (∀ q ∈ cs, ∀ w ∈ R.waiting, w.iv ≠ q.1 →
        (par.cfg k).sep (par.cfg k).a < q.2.gap w.iv) ∧
      (∀ q ∈ cs, ∀ P ∈ R.cores, ¬ P.iv.Sub q.2 → (par.cfg k).sep P.tag < q.2.gap P.iv) ∧
      (∀ w ∈ R.waiting, w.mass ≤ (par.cfg k).a → ∃ q ∈ cs, q.1 = w.iv) := by
  obtain ⟨cs, hcs, hp, hR'⟩ := done_cs (par.cfg k) o R R' evs h
  obtain ⟨hcp, _, _⟩ := A6_commit (par.cfg k) o R R' evs h
  refine ⟨cs, hR', hp, ?_, ?_, ?_⟩
  · intro q hq w hw hne
    rw [hcs] at hq
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hq
    obtain ⟨B, hB⟩ := hcp.1 U hU
    have : candIv (par.cfg k) R U.iv = B := by simp [candIv, hB]
    simp only [this]
    exact (cand_far _ R _ B hB).1 w hw hne
  · intro q hq P hP hn
    rw [hcs] at hq
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hq
    obtain ⟨B, hB⟩ := hcp.1 U hU
    have : candIv (par.cfg k) R U.iv = B := by simp [candIv, hB]
    simp only [this] at hn ⊢
    exact (cand_far _ R _ B hB).2 P hP hn
  · intro w hw hm
    have h1 : w.iv ∈ (R.eligible (par.cfg k)).map Wait.iv := by
      rw [A6.eligible_iv, A6.mem_sortIvs]
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨w, ⟨hw, hm⟩, rfl⟩
    obtain ⟨U, hU, hiv⟩ := List.mem_map.mp h1
    exact ⟨(U.iv, candIv (par.cfg k) R U.iv), by rw [hcs]; exact List.mem_map_of_mem hU, hiv⟩

/-- `sep t < g` gives the (K1) inequality for any tag pair with `min ≤ t`. -/
theorem k1_of_sep (par : RegParams) (k : ℕ) (t t' g : ℕ) (h : (par.cfg k).sep t < g) :
    par.A * ((min t t' : ℕ) : ℝ) ^ par.p < (g : ℝ) := by
  have h1 : par.A * (t : ℝ) ^ par.p < (g : ℝ) := by
    have h0 : 0 ≤ par.A * (t : ℝ) ^ par.p := mul_nonneg (A2.A_nonneg par)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have : ⌊par.A * (t : ℝ) ^ par.p⌋₊ < g := h
    exact (Nat.floor_lt h0).mp this
  have h2 : ((min t t' : ℕ) : ℝ) ^ par.p ≤ (t : ℝ) ^ par.p :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast min_le_left t t')
      (by linarith [par.p_gt])
  have := mul_le_mul_of_nonneg_left h2 (A2.A_nonneg par)
  linarith

/-- Membership in the filtered old cores, unpacked. -/
theorem mem_old_cores {R : Reg} {cs : List (Iv × Iv)} {P : Core}
    (hP : P ∈ R.cores.filter (fun P => cs.all (fun q => !decide (P.iv.Sub q.2)))) :
    P ∈ R.cores ∧ ∀ q ∈ cs, ¬ P.iv.Sub q.2 := by
  rw [List.mem_filter, List.all_eq_true] at hP
  refine ⟨hP.1, fun q hq => ?_⟩
  simpa using hP.2 q hq

/-! ## 4. The seven fields -/

/-- (K1) at the new clock: new cores against each other by the pair test (c2), new against a
surviving old core by the closure (`cand_far`), old against old unchanged. -/
theorem done_k1 (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle)
    (hWF : WFReg par k R) (hS : R.Stable (par.cfg k)) (hO : o.Admissible (par.cfg k) R)
    (R' : Reg) (evs : List Event) (h : R.round (par.cfg k) o = .done R' evs) :
    R'.K1 par := by
  have _ := hS
  have _ := hO
  obtain ⟨cs, hR', hp, hfw, hfc, hel⟩ := commit_facts par k R o R' evs h
  have hnn := pairwise_not_sub _ cs hp
  subst hR'
  unfold Reg.K1
  rw [commitAll_cores _ o cs hnn R, List.pairwise_append]
  refine ⟨List.Pairwise.sublist (List.filter_sublist ..) hWF.k1, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine hp.imp ?_
    intro q q' hq
    exact k1_of_sep par k _ _ _ (not_le.mp hq)
  · intro P hP Q hQ
    obtain ⟨hPc, hPn⟩ := mem_old_cores hP
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hQ
    have h1 := hfc q hq P hPc (hPn q hq)
    rw [A4a.gap_comm] at h1
    exact k1_of_sep par k _ _ _ h1

/-- (K4) at the new clock: a remaining waiting interval cuts no old core (old (K4); the old core is
not inside any `B`, and the surviving cores are those of `R`), and meets no new core (the new `B`
is at gap `> sep a` from every other waiting interval, stop (a)/(c1)). -/
theorem done_k4 (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle)
    (hWF : WFReg par k R) (hS : R.Stable (par.cfg k)) (hO : o.Admissible (par.cfg k) R)
    (R' : Reg) (evs : List Event) (h : R.round (par.cfg k) o = .done R' evs) :
    R'.K4 := by
  have _ := hS
  have _ := hO
  obtain ⟨cs, hR', hp, hfw, hfc, hel⟩ := commit_facts par k R o R' evs h
  have hnn := pairwise_not_sub _ cs hp
  subst hR'
  intro w hw P hP hm
  rw [mem_commitAll_waiting] at hw
  rw [mem_commitAll_cores _ o R cs hnn] at hP
  rcases hP with ⟨hPc, _⟩ | ⟨q, hq, rfl⟩
  · exact hWF.k4 w hw.1 P hPc hm
  · exfalso
    have h1 := hfw q hq w hw.1 (hw.2 q hq)
    have h2 : q.2.gap w.iv = 0 := A2.gap_eq_zero_of_meets hm
    omega

/-- (K5) at the new clock: old tags `≤ a_{k-1} < a_k`, new tags `= a_k`. -/
theorem done_k5 (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle)
    (hWF : WFReg par k R) (hS : R.Stable (par.cfg k)) (hO : o.Admissible (par.cfg k) R)
    (R' : Reg) (evs : List Event) (h : R.round (par.cfg k) o = .done R' evs) :
    R'.K5 par (k + 1) := by
  have _ := hS
  have _ := hO
  obtain ⟨cs, hR', hp, hfw, hfc, hel⟩ := commit_facts par k R o R' evs h
  have hnn := pairwise_not_sub _ cs hp
  subst hR'
  intro P hP
  rw [mem_commitAll_cores _ o R cs hnn] at hP
  rcases hP with ⟨hPc, _⟩ | ⟨q, hq, rfl⟩
  · exact (hWF.k5 P hPc).trans (A4a.a_lt_succ par k).le
  · exact le_rfl

/-- (tag schedule) at the new clock: old tags are `a_j`, `j ≤ k`; new tags are `a_{k+1}`
(index `k + 1` in `par.a`, the scale `a_k`). -/
theorem done_tag_sched (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle)
    (hWF : WFReg par k R) (hS : R.Stable (par.cfg k)) (hO : o.Admissible (par.cfg k) R)
    (R' : Reg) (evs : List Event) (h : R.round (par.cfg k) o = .done R' evs) :
    R'.TagSched par (k + 1) := by
  have _ := hS
  have _ := hO
  obtain ⟨cs, hR', hp, hfw, hfc, hel⟩ := commit_facts par k R o R' evs h
  have hnn := pairwise_not_sub _ cs hp
  subst hR'
  intro P hP
  rw [mem_commitAll_cores _ o R cs hnn] at hP
  rcases hP with ⟨hPc, _⟩ | ⟨q, hq, rfl⟩
  · obtain ⟨j, hj1, hj2, hj3⟩ := hWF.tag_sched P hPc
    exact ⟨j, hj1, by omega, hj3⟩
  · exact ⟨k + 1, by omega, le_rfl, rfl⟩

/-- (W) at the new clock: a remaining waiting object is not eligible, so its mass is `> a_k`. -/
theorem done_w (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle)
    (hWF : WFReg par k R) (hS : R.Stable (par.cfg k)) (hO : o.Admissible (par.cfg k) R)
    (R' : Reg) (evs : List Event) (h : R.round (par.cfg k) o = .done R' evs) :
    R'.WFloor par (k + 1) := by
  have _ := hS
  have _ := hO
  have _ := hWF
  obtain ⟨cs, hR', hp, hfw, hfc, hel⟩ := commit_facts par k R o R' evs h
  subst hR'
  intro w hw
  rw [mem_commitAll_waiting] at hw
  by_contra hlt
  have hm : w.mass ≤ (par.cfg k).a := not_lt.mp hlt
  obtain ⟨q, hq, hqw⟩ := hel w hw.1 hm
  exact hw.2 q hq hqw.symm

/-- The waiting intervals stay pairwise disjoint: the remaining waiting objects are a sublist. -/
theorem done_wait_disjoint (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle)
    (hWF : WFReg par k R) (hS : R.Stable (par.cfg k)) (hO : o.Admissible (par.cfg k) R)
    (R' : Reg) (evs : List Event) (h : R.round (par.cfg k) o = .done R' evs) :
    R'.waiting.Pairwise (fun w w' => ¬ w.iv.Meets w'.iv) := by
  have _ := hS
  have _ := hO
  obtain ⟨cs, hR', hp, hfw, hfc, hel⟩ := commit_facts par k R o R' evs h
  subst hR'
  rw [commitAll_waiting]
  exact List.Pairwise.sublist (List.filter_sublist ..) hWF.wait_disjoint

/-- (O) at the new clock: a live nonzero origin of `R'` was live, not inside any committed `C`,
so its waiting interval in `R` is not a committed `C` and remains. -/
theorem done_o (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle)
    (hWF : WFReg par k R) (hS : R.Stable (par.cfg k)) (hO : o.Admissible (par.cfg k) R)
    (R' : Reg) (evs : List Event) (h : R.round (par.cfg k) o = .done R' evs) :
    R'.OriginOK := by
  have _ := hS
  have _ := hO
  obtain ⟨cs, hR', hp, hfw, hfc, hel⟩ := commit_facts par k R o R' evs h
  subst hR'
  intro x hx hlive hnz
  rw [commitAll_origins] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  by_cases hany : cs.any (fun q => decide (y.iv.Sub q.1)) = true
  · simp [hany] at hlive
  · simp only [Bool.not_eq_true] at hany
    simp only [hany] at hlive hnz ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hlive hnz ⊢
    obtain ⟨w, hw, hsub⟩ := hWF.o y hy hlive hnz
    refine ⟨w, ?_, hsub⟩
    rw [mem_commitAll_waiting]
    refine ⟨hw, fun q hq heq => ?_⟩
    have := List.any_eq_false.mp hany q hq
    simp only [decide_eq_true_eq] at this
    exact this (heq ▸ hsub)

end PP.A4c
