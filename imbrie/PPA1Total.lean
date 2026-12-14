import imbrie.PPA1Stuck
import imbrie.PPA4a

/-!
# PPA1Total: `strongReg` terminates, the counting bounds, and the run induction

* the counting argument: the potential `2 * opCount + #eligible` falls at every round that is not
  `done` (a merger lowers `opCount` and does not raise `#eligible`; a raise lowers `#eligible`);
  `#eligible` is non-increasing through G2 and through mergers, so at most `n` raises, at most
  `n - 1` mergers; the fuel `3n + 1` suffices;
* the run induction: `CoTrace` (the pairs of one G2) and `Trace` (the rounds of the run).
-/

namespace PP.A1Total

open PP PP.A4a

/-! ## The number of eligible objects -/

/-- The number of eligible waiting objects. -/
def nElig (c : StepCfg) (R : Reg) : ℕ := R.waiting.countP (fun w => decide (w.mass ≤ c.a))

theorem length_eligible (c : StepCfg) (R : Reg) : (R.eligible c).length = nElig c R :=
  A1Stuck.length_eligible c R

theorem nElig_le_opCount (c : StepCfg) (R : Reg) : nElig c R ≤ R.opCount := by
  rw [API.opCount_eq]
  have := List.countP_le_length (l := R.waiting) (p := fun w => decide (w.mass ≤ c.a))
  unfold nElig
  omega

theorem countP_split {α : Type*} (p q : α → Bool) (l : List α) :
    l.countP p = l.countP (fun a => p a && q a) + l.countP (fun a => p a && !q a) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, ih]
    cases p x <;> cases q x <;> simp <;> omega

/-- A merge never raises the number of eligible objects, provided a waiting object lies in the
hull. -/
theorem nElig_merge_le (c : StepCfg) (R : Reg) (h : Iv) (hw : ∃ w ∈ R.waiting, w.iv.Sub h) :
    nElig c (R.merge h) ≤ nElig c R := by
  obtain ⟨w0, hw0, hs0⟩ := hw
  unfold nElig
  rw [API.merge_waiting, List.countP_append, List.countP_filter]
  rw [countP_split (fun w : Wait => decide (w.mass ≤ c.a)) (fun w : Wait => decide (w.iv.Sub h))
    R.waiting]
  have e1 : (R.waiting.countP (fun w => decide (w.mass ≤ c.a) && !decide (w.iv.Sub h))) =
      R.waiting.countP (fun a => decide (a.mass ≤ c.a) && !decide (a.iv.Sub h)) := rfl
  by_cases hn : (⟨h, API.mergeReq R h⟩ : Wait).mass ≤ c.a
  · have hpos : 0 < R.waiting.countP (fun w => decide (w.mass ≤ c.a) && decide (w.iv.Sub h)) := by
      rw [List.countP_pos_iff]
      refine ⟨w0, hw0, ?_⟩
      have h1 : w0.iv.len ≤ h.len := A4a.len_le_of_sub hs0
      have h2 : w0.req ≤ API.mergeReq R h := API.le_mergeReq_wait hw0 hs0
      have h3 : w0.mass ≤ (⟨h, API.mergeReq R h⟩ : Wait).mass := by
        simp only [Wait.mass]; omega
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨le_trans h3 hn, hs0⟩
    have : [(⟨h, API.mergeReq R h⟩ : Wait)].countP (fun w => decide (w.mass ≤ c.a)) = 1 := by
      simp [hn]
    rw [this]
    omega
  · have : [(⟨h, API.mergeReq R h⟩ : Wait)].countP (fun w => decide (w.mass ≤ c.a)) = 0 := by
      simp [hn]
    rw [this]
    omega

/-! ## `Admissible` depends on the cells only -/

theorem adm_of_cells (c : StepCfg) (R R' : Reg) (o : Oracle) (hO : o.Admissible c R)
    (h : R'.cells = R.cells) : o.Admissible c R' := by
  exact ⟨by simpa only [h] using hO.seed_cells, by simpa only [h] using hO.guard_cells,
    by simpa only [h] using hO.guard_contains, by simpa only [h] using hO.guard_reach⟩

/-! ## The trace of one G2 -/

/-- The trace of `coalesce`: from `R`, the pairs found by `findPair` on the intermediate registers
(each one `WFPre`), in the order of the events, down to a register with no pair. -/
inductive CoTrace (par : RegParams) (k : ℕ) : Reg → List Event → Reg → Prop
  | nil (R : Reg) (h : R.findPair (par.cfg k) = none) : CoTrace par k R [] R
  | cons (R : Reg) (x y : Obj) (evs : List Event) (R1 : Reg) (hP : WFPre par k R)
      (h : R.findPair (par.cfg k) = some (x, y))
      (t : CoTrace par k (R.merge (x.iv.hull y.iv)) evs R1) :
      CoTrace par k R (Event.stable x y :: evs) R1

/-- `coalesce` on a `WFPre` register is a `CoTrace`. -/
theorem coTrace_of_coalesce (par : RegParams) (k : ℕ) (f : ℕ) :
    ∀ (R R1 : Reg) (evs : List Event), WFPre par k R →
      R.coalesce (par.cfg k) f = some (R1, evs) → CoTrace par k R evs R1 := by
  induction f with
  | zero =>
    intro R R1 evs hP h
    unfold Reg.coalesce at h
    split at h
    · rename_i hf
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact CoTrace.nil _ hf
    · cases h
  | succ f ih =>
    intro R R1 evs hP h
    unfold Reg.coalesce at h
    split at h
    · rename_i hf
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact CoTrace.nil _ hf
    · rename_i x y hf
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨R2, ev2⟩, h2, h3⟩ := h
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact CoTrace.cons R x y ev2 R2 hP hf
        (ih _ _ _ (wfPre_findPair par k R x y hP hf) h2)

namespace CoTrace

variable {par : RegParams} {k : ℕ}

theorem cells_eq {R R1 : Reg} {evs : List Event} (t : CoTrace par k R evs R1) :
    R1.cells = R.cells := by
  induction t with
  | nil R _ => rfl
  | cons R x y evs R1 _ _ _ ih => rw [ih]; rfl

theorem stable {R R1 : Reg} {evs : List Event} (t : CoTrace par k R evs R1) :
    R1.Stable (par.cfg k) := by
  induction t with
  | nil R h => exact h
  | cons R x y evs R1 _ _ _ ih => exact ih

theorem wfPre {R R1 : Reg} {evs : List Event} (t : CoTrace par k R evs R1) (hP : WFPre par k R) :
    WFPre par k R1 := by
  induction t with
  | nil R _ => exact hP
  | cons R x y evs R1 _ h _ ih => exact ih (wfPre_findPair par k R x y hP h)

theorem opCount_le {R R1 : Reg} {evs : List Event} (t : CoTrace par k R evs R1) :
    R1.opCount + evs.length ≤ R.opCount := by
  induction t with
  | nil R _ => simp
  | cons R x y evs R1 _ h _ ih =>
    have := A1Fuel.opCount_findPair_lt (par.cfg k) R x y h
    simp only [List.length_cons]
    omega

theorem nElig_le {R R1 : Reg} {evs : List Event} (t : CoTrace par k R evs R1)
    (hP : WFPre par k R) : nElig (par.cfg k) R1 ≤ nElig (par.cfg k) R := by
  induction t with
  | nil R _ => exact le_rfl
  | cons R x y evs R1 _ h _ ih =>
    have hP' := wfPre_findPair par k R x y hP h
    obtain ⟨hx, hy⟩ := A1Fuel.findPair_mem _ R x y h
    obtain ⟨_, hw, _⟩ := A1Fuel.findPair_spec _ R x y h
    exact (ih hP').trans (nElig_merge_le _ R _ (obj_wait_sub R x y hx hy hw))

/-- Every event of a `CoTrace` is a `stable` merger of a pair `findPair` returned on a `WFPre`
register. -/
theorem events {R R1 : Reg} {evs : List Event} (t : CoTrace par k R evs R1) :
    ∀ e ∈ evs, ∃ (Rp : Reg) (x y : Obj), WFPre par k Rp ∧
      Rp.findPair (par.cfg k) = some (x, y) ∧ e = Event.stable x y := by
  induction t with
  | nil R _ => intro e he; simp at he
  | cons R x y evs R1 hP h _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨R, x, y, hP, h, rfl⟩
    · exact ih e he

theorem waiting_ne_nil {R R1 : Reg} {evs : List Event} (t : CoTrace par k R evs R1)
    (hne : evs ≠ []) : R1.waiting ≠ [] := by
  induction t with
  | nil R _ => exact absurd rfl hne
  | cons R x y evs R1 _ _ t ih =>
    by_cases he : evs = []
    · subst he
      cases t with
      | nil _ _ =>
        rw [API.merge_waiting]
        simp
    · exact ih he

theorem mergerCount_eq {evs : List Event}
    (h : ∀ e ∈ evs, ∃ x y, e = Event.stable x y) : mergerCount evs = evs.length := by
  unfold mergerCount
  rw [List.filter_eq_self.mpr]
  intro e he
  obtain ⟨x, y, rfl⟩ := h e he
  rfl

end CoTrace

theorem raiseCount_stable {evs : List Event}
    (h : ∀ e ∈ evs, ∃ x y, e = Event.stable x y) : raiseCount evs = 0 := by
  unfold raiseCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he
  obtain ⟨x, y, rfl⟩ := h e he
  simp [Event.isRaise]

theorem CoTrace.stable_events {par : RegParams} {k : ℕ} {R R1 : Reg} {evs : List Event}
    (t : CoTrace par k R evs R1) : ∀ e ∈ evs, ∃ x y, e = Event.stable x y := by
  intro e he
  obtain ⟨_, x, y, _, _, rfl⟩ := t.events e he
  exact ⟨x, y, rfl⟩

theorem mergerCount_append (l1 l2 : List Event) :
    mergerCount (l1 ++ l2) = mergerCount l1 + mergerCount l2 := by
  simp [mergerCount, List.filter_append]

theorem raiseCount_append (l1 l2 : List Event) :
    raiseCount (l1 ++ l2) = raiseCount l1 + raiseCount l2 := by
  simp [raiseCount, List.filter_append]

/-! ## One round that is not `done` -/

/-- What a `next` round of a stable `WFReg` register does: the new register is `WFPre`, and it is
the merge of a hull that contains a waiting object, or a raise. -/
theorem next_facts (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle)
    (hWF : WFReg par k R) (R' : Reg) (ev : Event) (h : R.round (par.cfg k) o = .next R' ev) :
    WFPre par k R' ∧
      ((∃ h' : Iv, (∃ w ∈ R.waiting, w.iv.Sub h') ∧ R' = R.merge h') ∨
        ∃ C, R' = R.raise C (par.cfg k).b) := by
  have hP := WFReg.toPre hWF
  have hcore : ∀ P ∈ R.cores, R.NoCut P.iv := fun P hP => A2_core_noCut par R hWF.k1 P hP
  have hel : ∀ U ∈ R.eligible (par.cfg k), R.NoCut U.iv ∧ ∃ w ∈ R.waiting, w.iv = U.iv := by
    intro U hU
    obtain ⟨w, hw, hiv, _⟩ := A6.eligible_mem _ R U hU
    exact ⟨hiv ▸ hWF.k4 w hw, w, hw, hiv⟩
  have hwi : ∀ X ∈ R.waiting.map Wait.iv, R.NoCut X := by
    intro X hX
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hX
    exact hWF.k4 w hw
  rcases A6.round_next_cases _ o R R' ev h with hs | ⟨cs, C, C', hs, hp, rfl, rfl⟩ |
      ⟨cs, q, hs, hp, hf, rfl, rfl⟩
  · obtain ⟨U, hU, X, rfl, hX⟩ :=
      A2.scanC_stop' _ R hcore hWF.k2 hWF.cells_disjoint _ _ R' ev hs
    obtain ⟨hU1, w, hw, hiv⟩ := hel U hU
    have hsub : ∃ w ∈ R.waiting, w.iv.Sub (U.iv.hull X) :=
      ⟨w, hw, hiv ▸ A1Fuel.Sub_hull_left _ _⟩
    refine ⟨wfPre_merge par k R _ hP (A2_hull_noCut _ _ _ hU1 ?_) hsub,
      Or.inl ⟨_, hsub, rfl⟩⟩
    rcases hX with hX | ⟨P, hP', rfl⟩
    · exact hwi X hX
    · exact hcore P hP'
  · obtain ⟨h1, _⟩ := A6.scanC_allOk _ R _ [] cs hs
    simp only [List.reverse_nil, List.nil_append] at h1
    obtain ⟨⟨q1, hq1, hq1e⟩, ⟨q2, hq2, hq2e⟩⟩ := A2.pairStop_mem _ C C' cs hp
    rw [h1] at hq1 hq2
    obtain ⟨U1, hU1, rfl⟩ := List.mem_map.mp hq1
    obtain ⟨U2, hU2, rfl⟩ := List.mem_map.mp hq2
    obtain ⟨n1, w, hw, hiv⟩ := hel U1 hU1
    have hsub : ∃ w ∈ R.waiting, w.iv.Sub (C.hull C') := by
      refine ⟨w, hw, ?_⟩
      rw [← hq1e]
      exact hiv ▸ A1Fuel.Sub_hull_left _ _
    exact ⟨wfPre_merge par k R _ hP
      (A2_hull_noCut _ _ _ (hq1e ▸ n1) (hq2e ▸ (hel U2 hU2).1)) hsub, Or.inl ⟨_, hsub, rfl⟩⟩
  · exact ⟨wfPre_raise par k R _ hP, Or.inr ⟨_, rfl⟩⟩

/-- A `done` round only commits: its events are births. -/
theorem done_births (c : StepCfg) (o : Oracle) (R R' : Reg) (evs : List Event)
    (h : R.round c o = .done R' evs) : mergerCount evs = 0 ∧ raiseCount evs = 0 := by
  obtain ⟨_, _, rfl⟩ := A6_commit c o R R' evs h
  simp [mergerCount, raiseCount, List.filter_map, Function.comp_def, Event.isMerger,
    Event.isRaise]

theorem count_single_merger (ev : Event) (h : ev.isMerger = true) :
    mergerCount [ev] = 1 ∧ raiseCount [ev] = 0 := by
  cases ev <;> first | exact ⟨rfl, rfl⟩ | (simp [Event.isMerger] at h)

theorem count_single_raise (ev : Event) (h : ev.isRaise = true) :
    mergerCount [ev] = 0 ∧ raiseCount [ev] = 1 := by
  cases ev <;> first | exact ⟨rfl, rfl⟩ | (simp [Event.isRaise] at h)

/-- The facts about `coalesce` with its natural fuel on a `WFPre` register. -/
theorem coal_facts (par : RegParams) (k : ℕ) (R R1 : Reg) (evs : List Event) (hP : WFPre par k R)
    (hc : R.coalesce (par.cfg k) R.opCount = some (R1, evs)) :
    CoTrace par k R evs R1 ∧ WFReg par k R1 ∧ R1.Stable (par.cfg k) := by
  have t := coTrace_of_coalesce par k _ R R1 evs hP hc
  exact ⟨t, wfReg_of_pre_stable par k _ R1 (t.wfPre hP) t.stable, t.stable⟩

/-! ## The counting induction -/

/-- **The counting induction.**  From a `WFPre` register `R` (cells admissible for the oracle) and
fuel `f ≥ 2 * opCount R + #eligible R + 1`, `runFuel` ends with `done`; the events added are at
most `opCount R - 1` mergers (in the form `= 0 ∨ + 1 ≤ opCount R`) and at most `#eligible R`
raises. -/
theorem run_count (par : RegParams) (k : ℕ) (o : Oracle) :
    ∀ (f : ℕ) (R : Reg) (log : List Event), WFPre par k R → o.Admissible (par.cfg k) R →
      2 * R.opCount + nElig (par.cfg k) R + 1 ≤ f →
      ∃ R' log', runFuel (par.cfg k) o f R log = .done R' (log ++ log') ∧
        (mergerCount log' = 0 ∨ mergerCount log' + 1 ≤ R.opCount) ∧
        raiseCount log' ≤ nElig (par.cfg k) R := by
  intro f
  induction f with
  | zero => intro R log _ _ h; omega
  | succ f ih =>
    intro R log hP hO hf
    obtain ⟨R1, evs, hc, -, -⟩ := coalesce_wf par k R hP
    obtain ⟨t, hW1, hS1⟩ := coal_facts par k R R1 evs hP hc
    have hO1 : o.Admissible (par.cfg k) R1 := adm_of_cells _ R R1 o hO t.cells_eq
    have hm : mergerCount evs = evs.length := CoTrace.mergerCount_eq t.stable_events
    have hr0 : raiseCount evs = 0 := raiseCount_stable t.stable_events
    have hoc := t.opCount_le
    have hnE := t.nElig_le hP
    have hJc : mergerCount evs = 0 ∨ mergerCount evs + 1 ≤ R.opCount := by
      by_cases he : evs = []
      · left; rw [he]; rfl
      · right
        have h1 := t.waiting_ne_nil he
        have h2 : 0 < R1.waiting.length := List.length_pos_iff.mpr h1
        have h3 := API.opCount_eq R1
        omega
    cases hr : R1.round (par.cfg k) o with
    | stuck => exact (A1Stuck.round_not_stuck par k R1 o hW1 hS1 hO1 hr).elim
    | done R2 evs2 =>
      obtain ⟨hm2, hr2⟩ := done_births _ o R1 R2 evs2 hr
      refine ⟨R2, evs ++ evs2, ?_, ?_, ?_⟩
      · simp only [runFuel, hc, hr, List.append_assoc]
      · rw [mergerCount_append, hm2]
        omega
      · rw [raiseCount_append, hr2, hr0]
        omega
    | next R3 ev =>
      obtain ⟨hP3, hfacts⟩ := next_facts par k R1 o hW1 R3 ev hr
      obtain ⟨hcells, -⟩ := A6_stop_only_merge (par.cfg k) o R1 R3 ev hr |>.2
      have hO3 : o.Admissible (par.cfg k) R3 := adm_of_cells _ R1 R3 o hO1 hcells
      have hpot := A1Stuck.round_potential par k R1 o hW1 hS1 hO1 R3 ev hr
      rcases hpot with ⟨hev, hlt⟩ | ⟨hev, heq, hlt⟩
      · -- a merger
        obtain ⟨h', hw', hR3⟩ : ∃ h' : Iv, (∃ w ∈ R1.waiting, w.iv.Sub h') ∧ R3 = R1.merge h' := by
          rcases hfacts with h | ⟨C, hC⟩
          · exact h
          · rw [hC, API.raise_opCount] at hlt
            exact absurd hlt (lt_irrefl _)
        have hn3 : nElig (par.cfg k) R3 ≤ nElig (par.cfg k) R1 := by
          rw [hR3]; exact nElig_merge_le _ R1 h' hw'
        have hpos : 0 < R3.opCount := by
          have h1 : 0 < R3.waiting.length := by
            rw [hR3, API.merge_waiting]; simp
          have h3 := API.opCount_eq R3
          omega
        obtain ⟨R', log', hrun, hJ, hRz⟩ :=
          ih R3 (log ++ evs ++ [ev]) hP3 hO3 (by omega)
        obtain ⟨hm1, hr1⟩ := count_single_merger ev hev
        refine ⟨R', evs ++ [ev] ++ log', ?_, ?_, ?_⟩
        · simp only [runFuel, hc, hr]
          rw [hrun]
          simp only [List.append_assoc]
        · rw [mergerCount_append, mergerCount_append, hm1]
          right
          omega
        · rw [raiseCount_append, raiseCount_append, hr1, hr0]
          omega
      · -- a raise
        have hev' : ¬ ev.isMerger = true := by
          cases ev <;> simp_all [Event.isRaise, Event.isMerger]
        have hn3 : nElig (par.cfg k) R3 < nElig (par.cfg k) R1 := by
          rw [← length_eligible, ← length_eligible]; exact hlt
        obtain ⟨R', log', hrun, hJ, hRz⟩ :=
          ih R3 (log ++ evs ++ [ev]) hP3 hO3 (by omega)
        obtain ⟨hm1, hr1⟩ := count_single_raise ev hev
        refine ⟨R', evs ++ [ev] ++ log', ?_, ?_, ?_⟩
        · simp only [runFuel, hc, hr]
          rw [hrun]
          simp only [List.append_assoc]
        · rw [mergerCount_append, mergerCount_append, hm1]
          rcases hJ with hJ | hJ
          · rw [hJ]
            simpa using hJc
          · right
            omega
        · rw [raiseCount_append, raiseCount_append, hr1, hr0]
          omega

/-! ## `total` -/

theorem total_aux (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle)
    (hWF : WFReg par k R) (hO : o.Admissible (par.cfg k) R) :
    WFPre par k (R.g1 (par.cfg k) o.seeds) ∧ o.Admissible (par.cfg k) (R.g1 (par.cfg k) o.seeds) :=
  ⟨wfPre_g1 par k R o (WFReg.toPre hWF) hO, adm_of_cells _ R _ o hO rfl⟩

theorem total (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle)
    (hWF : WFReg par k R) (hO : o.Admissible (par.cfg k) R) :
    ∃ R' log, strongRegResult (par.cfg k) o R = .done R' log ∧
      mergerCount log ≤ (R.g1 (par.cfg k) o.seeds).opCount - 1 ∧
      raiseCount log ≤ 2 * (R.g1 (par.cfg k) o.seeds).opCount - 1 := by
  obtain ⟨hP, hO0⟩ := total_aux par k R o hWF hO
  have hE := nElig_le_opCount (par.cfg k) (R.g1 (par.cfg k) o.seeds)
  obtain ⟨R', log', hrun, hJ, hRz⟩ := run_count par k o
    (fuelBound (R.g1 (par.cfg k) o.seeds).opCount) (R.g1 (par.cfg k) o.seeds) [] hP hO0
    (by unfold fuelBound; omega)
  refine ⟨R', log', ?_, ?_, ?_⟩
  · unfold strongRegResult
    rw [hrun, List.nil_append]
  · omega
  · omega

/-! ## The run induction -/

/-- The trace of `runFuel`: from the register `R` (the input of a G2) with the log so far `pre`,
to the final register `R'` and the final log `log`.  One constructor per round.  In a round, `R1`
is the register after G2 (`CoTrace`), stable and `WFReg`; `done` ends the run with the commit,
`next` goes on with the register `R3` and the log `pre ++ evsc ++ [ev]` (the order of `runFuel`). -/
inductive Trace (par : RegParams) (k : ℕ) (o : Oracle) :
    Reg → List Event → Reg → List Event → Prop
  | done (R : Reg) (pre evsc : List Event) (R1 R2 : Reg) (evs2 : List Event)
      (t : CoTrace par k R evsc R1) (hW : WFReg par k R1) (hS : R1.Stable (par.cfg k))
      (hr : R1.round (par.cfg k) o = .done R2 evs2) :
      Trace par k o R pre R2 (pre ++ evsc ++ evs2)
  | next (R : Reg) (pre evsc : List Event) (R1 R3 : Reg) (ev : Event) (R' : Reg)
      (log : List Event)
      (t : CoTrace par k R evsc R1) (hW : WFReg par k R1) (hS : R1.Stable (par.cfg k))
      (hr : R1.round (par.cfg k) o = .next R3 ev)
      (rest : Trace par k o R3 (pre ++ evsc ++ [ev]) R' log) :
      Trace par k o R pre R' log

/-- `runFuel` that ends with `done` from a `WFPre` register is a `Trace`. -/
theorem trace_of_run (par : RegParams) (k : ℕ) (o : Oracle) :
    ∀ (f : ℕ) (R : Reg) (log : List Event) (R' : Reg) (log2 : List Event), WFPre par k R →
      runFuel (par.cfg k) o f R log = .done R' log2 → Trace par k o R log R' log2 := by
  intro f
  induction f with
  | zero => intro R log R' log2 _ h; simp [runFuel] at h
  | succ f ih =>
    intro R log R' log2 hP h
    rcases hc : R.coalesce (par.cfg k) R.opCount with _ | ⟨R1, evs⟩
    · simp [runFuel, hc] at h
    · obtain ⟨t, hW1, hS1⟩ := coal_facts par k R R1 evs hP hc
      cases hr : R1.round (par.cfg k) o with
      | next R3 ev =>
        simp only [runFuel, hc, hr] at h
        exact Trace.next R log evs R1 R3 ev R' log2 t hW1 hS1 hr
          (ih R3 _ R' log2 (next_facts par k R1 o hW1 R3 ev hr).1 h)
      | done R2 evs2 =>
        simp only [runFuel, hc, hr, Result.done.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Trace.done R log evs R1 R2 evs2 t hW1 hS1 hr
      | stuck =>
        simp [runFuel, hc, hr] at h

/-- **The run of `strongReg`** (for `done`, which `total` shows is always the case): the `Trace`
of the run, and `strongReg`, `strongRegLog` are the final register and log. -/
theorem strong_trace (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle)
    (hWF : WFReg par k R) (hO : o.Admissible (par.cfg k) R) :
    ∃ R' log, strongRegResult (par.cfg k) o R = .done R' log ∧
      strongReg (par.cfg k) o R = R' ∧ strongRegLog (par.cfg k) o R = (R', log) ∧
      Trace par k o (R.g1 (par.cfg k) o.seeds) [] R' log := by
  obtain ⟨R', log, hd, -, -⟩ := total par k R o hWF hO
  have hlog : strongRegLog (par.cfg k) o R = (R', log) := by
    unfold strongRegLog; rw [hd]
  refine ⟨R', log, hd, ?_, hlog, ?_⟩
  · unfold strongReg; rw [hlog]
  · exact trace_of_run par k o _ _ [] R' log (total_aux par k R o hWF hO).1 hd

end PP.A1Total
