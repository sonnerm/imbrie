import imbrie.RSDefs
import imbrie.PPA4
import imbrie.PPA2b

/-! # RS · batch B: what the operator side reads of the register step (`RS_workorder.md`)

Facts about `PP.strongRegLog` (the register after the step and its log), in the form the operator
side uses them:

* generic (every configuration, oracle and register; induction over `runFuel`): cells, cores and
  origins change only at a commit, waiting intervals only grow (`gen_*`);
* the first clock (`first_clock`): from the empty register the step is G1 and G2 only, makes no
  birth, and gives `WFReg par 0` (the case below Theorem K: no theorem of `PP` covers it);
* for `WFReg par k` and admissible oracles (`birth_*`): for every birth `(C, B, S)` of the log,
  `C ⊆ B ⊆ S = guard B`, `B` contains the collar of `C`, the guards are pairwise disjoint, `B`
  cuts no core, A2b, and the core `(B, a, S)` and the cell `S` are in the register after the step.

`StepFacts` collects them for the configuration `cfg par k` of PX clock `k`; `stepFacts` is proved
here from the items above and `PP.A4_theoremK`. -/

noncomputable section
open scoped Classical

namespace PX.RS

/-! ## Helpers: the run loop changes only waiting objects, and these only grow -/

/-- The invariant of the run loop relative to the register `R0` after G1: cells, cores and origins
unchanged, every waiting interval contains a waiting interval of `R0`. -/
def rsB_Inv (R0 R : PP.Reg) : Prop :=
  R.cells = R0.cells ∧ R.cores = R0.cores ∧ R.origins = R0.origins ∧
    ∀ w ∈ R.waiting, ∃ w0 ∈ R0.waiting, w0.iv.Sub w.iv

theorem rsB_Inv_refl (R : PP.Reg) : rsB_Inv R R :=
  ⟨rfl, rfl, rfl, fun w hw => ⟨w, hw, ⟨le_rfl, le_rfl⟩⟩⟩

theorem rsB_Inv_merge {R0 R : PP.Reg} {h : PP.Iv} (hI : rsB_Inv R0 R)
    (hw : ∃ w ∈ R.waiting, w.iv.Sub h) : rsB_Inv R0 (R.merge h) := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  refine ⟨h1, h2, h3, ?_⟩
  intro v hv
  rcases (PP.API.mem_merge_waiting R h v).mp hv with ⟨hv, _⟩ | rfl
  · exact h4 v hv
  · obtain ⟨w, hw1, hw2⟩ := hw
    obtain ⟨w0, hw0, hs⟩ := h4 w hw1
    exact ⟨w0, hw0, PP.A2.sub_trans hs hw2⟩

theorem rsB_Inv_raise {R0 R : PP.Reg} {C : PP.Iv} {b : ℕ} (hI : rsB_Inv R0 R) :
    rsB_Inv R0 (R.raise C b) := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  refine ⟨h1, h2, h3, ?_⟩
  intro v hv
  rcases (PP.API.mem_raise_waiting R C b v).mp hv with ⟨u, hu, _, hv'⟩ | ⟨u, hu, _, hv'⟩
  · rw [hv']; exact h4 u hu
  · rw [hv']; exact h4 u hu

theorem rsB_Inv_findPair (c : PP.StepCfg) {R0 R : PP.Reg} {x y : PP.Obj} (hI : rsB_Inv R0 R)
    (h : R.findPair c = some (x, y)) : rsB_Inv R0 (R.merge (x.iv.hull y.iv)) := by
  obtain ⟨hx, hy⟩ := PP.A1Fuel.findPair_mem c R x y h
  obtain ⟨_, hw, _⟩ := PP.A1Fuel.findPair_spec c R x y h
  exact rsB_Inv_merge hI (PP.A4a.obj_wait_sub R x y hx hy hw)

/-- G2 keeps an invariant that every merge of a `findPair` pair keeps. -/
theorem rsB_coalesce_ind (c : PP.StepCfg) (Q : PP.Reg → Prop)
    (hm : ∀ R x y, Q R → R.findPair c = some (x, y) → Q (R.merge (x.iv.hull y.iv))) (f : ℕ) :
    ∀ (R R1 : PP.Reg) (evs : List PP.Event), Q R → R.coalesce c f = some (R1, evs) → Q R1 := by
  induction f with
  | zero =>
    intro R R1 evs hP h
    unfold PP.Reg.coalesce at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact hP
    · cases h
  | succ f ih =>
    intro R R1 evs hP h
    unfold PP.Reg.coalesce at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact hP
    · rename_i x y hf
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨R2, ev2⟩, h2, h3⟩ := h
      simp only [Prod.mk.injEq] at h3
      rw [← h3.1]
      exact ih _ _ _ (hm R x y hP hf) h2

theorem rsB_Inv_coTrace {par : PP.RegParams} {k : ℕ} (R0 : PP.Reg) {R R1 : PP.Reg}
    {evs : List PP.Event} (t : PP.A1Total.CoTrace par k R evs R1) (hI : rsB_Inv R0 R) :
    rsB_Inv R0 R1 := by
  induction t with
  | nil R _ => exact hI
  | cons R x y evs R1 _ h _ ih => exact ih (rsB_Inv_findPair _ hI h)

theorem rsB_scanC_stop (c : PP.StepCfg) (R : PP.Reg) (Us : List PP.Wait) :
    ∀ (acc : List (PP.Iv × PP.Iv)) (R' : PP.Reg) (ev : PP.Event),
      PP.Reg.scanC c R Us acc = .stop R' ev → (∀ U ∈ Us, ∃ w ∈ R.waiting, w.iv = U.iv) →
      ∃ h, R' = R.merge h ∧ ∃ w ∈ R.waiting, w.iv.Sub h := by
  induction Us with
  | nil => intro acc R' ev h; simp [PP.Reg.scanC] at h
  | cons U Us ih =>
    intro acc R' ev h hU
    obtain ⟨w, hw, hwU⟩ := hU U (List.mem_cons_self ..)
    simp only [PP.Reg.scanC] at h
    cases hc : R.cand c U.iv with
    | ok B =>
      rw [hc] at h
      exact ih _ _ _ h (fun V hV => hU V (List.mem_cons_of_mem _ hV))
    | stopA U' =>
      rw [hc] at h
      simp only [PP.Reg.ScanOut.stop.injEq] at h
      exact ⟨_, h.1.symm, w, hw, hwU ▸ PP.A1Fuel.Sub_hull_left _ _⟩
    | stopB P =>
      rw [hc] at h
      simp only [PP.Reg.ScanOut.stop.injEq] at h
      exact ⟨_, h.1.symm, w, hw, hwU ▸ PP.A1Fuel.Sub_hull_left _ _⟩
    | stopC1 U' =>
      rw [hc] at h
      simp only [PP.Reg.ScanOut.stop.injEq] at h
      exact ⟨_, h.1.symm, w, hw, hwU ▸ PP.A1Fuel.Sub_hull_left _ _⟩
    | stuck => rw [hc] at h; cases h

theorem rsB_pairStop_mem (c : PP.StepCfg) :
    ∀ (l : List (PP.Iv × PP.Iv)) (C C' : PP.Iv), PP.Reg.pairStop c l = some (C, C') →
      ∃ B, (C, B) ∈ l := by
  intro l
  induction l with
  | nil => intro C C' h; simp [PP.Reg.pairStop] at h
  | cons q rest ih =>
    intro C C' h
    obtain ⟨C0, B0⟩ := q
    unfold PP.Reg.pairStop at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨B0, List.mem_cons_self ..⟩
    · obtain ⟨B, hB⟩ := ih C C' h
      exact ⟨B, List.mem_cons_of_mem _ hB⟩

theorem rsB_Inv_next (c : PP.StepCfg) (o : PP.Oracle) {R0 R R' : PP.Reg} {ev : PP.Event}
    (h : R.round c o = .next R' ev) (hI : rsB_Inv R0 R) : rsB_Inv R0 R' := by
  have hE : ∀ U ∈ R.eligible c, ∃ w ∈ R.waiting, w.iv = U.iv := by
    intro U hU
    obtain ⟨w, hw, hiv, _⟩ := PP.A6.eligible_mem c R U hU
    exact ⟨w, hw, hiv⟩
  rcases PP.A6.round_next_cases c o R R' ev h with hs | ⟨cs, C, C', hs, hp, rfl, _⟩ |
    ⟨cs, q, _, _, _, rfl, _⟩
  · obtain ⟨h0, rfl, hw⟩ := rsB_scanC_stop c R _ [] R' ev hs hE
    exact rsB_Inv_merge hI hw
  · apply rsB_Inv_merge hI
    obtain ⟨h1, _⟩ := PP.A6.scanC_allOk c R _ [] cs hs
    obtain ⟨B, hB⟩ := rsB_pairStop_mem c cs C C' hp
    rw [h1] at hB
    simp only [List.reverse_nil, List.nil_append, List.mem_map, Prod.mk.injEq] at hB
    obtain ⟨U, hU, rfl, -⟩ := hB
    obtain ⟨w, hw, hwU⟩ := hE U hU
    exact ⟨w, hw, hwU ▸ PP.A1Fuel.Sub_hull_left _ _⟩
  · exact rsB_Inv_raise hI

/-- The generic run: the last round starts from a register of the invariant. -/
theorem rsB_run (c : PP.StepCfg) (o : PP.Oracle) (R0 : PP.Reg) (f : ℕ) :
    ∀ (R : PP.Reg) (log : List PP.Event) (R' : PP.Reg) (log' : List PP.Event), rsB_Inv R0 R →
      PP.runFuel c o f R log = .done R' log' →
      ∃ Rl pre evs2, log' = pre ++ evs2 ∧ rsB_Inv R0 Rl ∧ Rl.round c o = .done R' evs2 := by
  induction f with
  | zero => intro R log R' log' _ h; simp [PP.runFuel] at h
  | succ f ih =>
    intro R log R' log' hI h
    rcases hc : R.coalesce c R.opCount with _ | ⟨R1, evs⟩
    · simp [PP.runFuel, hc] at h
    · have hI1 : rsB_Inv R0 R1 :=
        rsB_coalesce_ind c (rsB_Inv R0) (fun R x y hI hf => rsB_Inv_findPair c hI hf) _ R R1 evs
          hI hc
      cases hr : R1.round c o with
      | next R3 ev =>
        simp only [PP.runFuel, hc, hr] at h
        exact ih R3 _ R' log' (rsB_Inv_next c o hr hI1) h
      | done R2 evs2 =>
        simp only [PP.runFuel, hc, hr, PP.Result.done.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨R1, log ++ evs, evs2, rfl, hI1, hr⟩
      | stuck => simp [PP.runFuel, hc, hr] at h

/-! ### The commit fold, generic -/

theorem rsB_commit_cells_old (c : PP.StepCfg) (o : PP.Oracle) (cs : List (PP.Iv × PP.Iv)) :
    ∀ (R : PP.Reg), ∀ d ∈ R.cells,
      d ∈ (PP.Reg.commitAll c o R cs).1.cells ∨ ∃ q ∈ cs, d.Sub (o.guard q.2) := by
  induction cs with
  | nil => intro R d hd; exact Or.inl hd
  | cons q cs ih =>
    intro R d hd
    by_cases hs : d.Sub (o.guard q.2)
    · exact Or.inr ⟨q, List.mem_cons_self .., hs⟩
    · have hd1 : d ∈ (PP.Reg.commitOne c R q.1 q.2 (o.guard q.2)).cells := by
        simp only [PP.Reg.commitOne, List.mem_append, List.mem_filter]
        exact Or.inl ⟨hd, by simpa using hs⟩
      rcases ih _ d hd1 with h | ⟨q', hq', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq', h⟩

theorem rsB_commit_cores_old (c : PP.StepCfg) (o : PP.Oracle) (cs : List (PP.Iv × PP.Iv)) :
    ∀ (R : PP.Reg), ∀ P ∈ R.cores,
      P ∈ (PP.Reg.commitAll c o R cs).1.cores ∨ ∃ q ∈ cs, P.iv.Sub q.2 := by
  induction cs with
  | nil => intro R P hP; exact Or.inl hP
  | cons q cs ih =>
    intro R P hP
    by_cases hs : P.iv.Sub q.2
    · exact Or.inr ⟨q, List.mem_cons_self .., hs⟩
    · have hP1 : P ∈ (PP.Reg.commitOne c R q.1 q.2 (o.guard q.2)).cores := by
        simp only [PP.Reg.commitOne, List.mem_append, List.mem_filter]
        exact Or.inl ⟨hP, by simpa using hs⟩
      rcases ih _ P hP1 with h | ⟨q', hq', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq', h⟩

theorem rsB_births_map (o : PP.Oracle) (cs : List (PP.Iv × PP.Iv)) :
    births (cs.map (fun q => PP.Event.birth q.1 q.2 (o.guard q.2))) =
      cs.map (fun q => (q.1, q.2, o.guard q.2)) := by
  induction cs with
  | nil => rfl
  | cons q cs ih =>
    simp only [List.map_cons, births, List.filterMap_cons] at ih ⊢
    rw [ih]

theorem rsB_births_append (l1 l2 : List PP.Event) :
    births (l1 ++ l2) = births l1 ++ births l2 := by
  simp [births, List.filterMap_append]

theorem rsB_mem_births (o : PP.Oracle) (pre : List PP.Event) (cs : List (PP.Iv × PP.Iv))
    (e : PP.Iv × PP.Iv × PP.Iv) :
    e ∈ births (pre ++ cs.map (fun q => PP.Event.birth q.1 q.2 (o.guard q.2))) ↔
      e ∈ births pre ∨ ∃ q ∈ cs, e = (q.1, q.2, o.guard q.2) := by
  rw [rsB_births_append, rsB_births_map, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, hq, rfl⟩
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, hq, rfl⟩

/-- A waiting object after G1: an old one, or on the interval of a nonzero seed. -/
theorem rsB_g1_waiting (c : PP.StepCfg) (R : PP.Reg) (seeds : List PP.Seed) :
    ∀ w ∈ (R.g1 c seeds).waiting, w ∈ R.waiting ∨ ∃ s ∈ seeds, s.nz = true ∧ s.iv = w.iv := by
  intro w hw
  simp only [PP.Reg.g1, List.mem_append, List.mem_map] at hw
  rcases hw with hw | ⟨I, hI, rfl⟩
  · exact Or.inl hw
  · right
    rw [PP.A4a.mem_dedup] at hI
    rcases hI with hI | hI
    · simp at hI
    · simp only [List.mem_map, List.mem_filter] at hI
      obtain ⟨s, ⟨hs, hnz⟩, rfl⟩ := hI
      exact ⟨s, hs, hnz, rfl⟩

/-- **The generic step**: the log ends with the events `evs2` of the last round, which starts from a
register `Rl` of the invariant relative to the register after G1, and is either nothing or the
commit of a list `cs`. -/
theorem rsB_gen (c : PP.StepCfg) (o : PP.Oracle) (R : PP.Reg) :
    ∃ Rl pre cs, (PP.strongRegLog c o R).2 = pre ++ cs.map (fun q => PP.Event.birth q.1 q.2 (o.guard q.2)) ∧
      rsB_Inv (R.g1 c o.seeds) Rl ∧ (PP.strongRegLog c o R).1 = (PP.Reg.commitAll c o Rl cs).1 := by
  unfold PP.strongRegLog
  split
  · rename_i R' log hd
    obtain ⟨Rl, pre, evs2, hlog, hI, hr⟩ :=
      rsB_run c o _ _ _ [] R' log (rsB_Inv_refl _) hd
    rcases PP.A6.round_done_cases c o Rl R' evs2 hr with ⟨_, hR, he⟩ |
      ⟨cs, _, _, _, hR, he⟩
    · exact ⟨Rl, pre, [], by simpa [he] using hlog, hI, by rw [hR]; rfl⟩
    · exact ⟨Rl, pre, cs, by rw [hlog, he], hI, hR⟩
  · exact ⟨R.g1 c o.seeds, [], [], rfl, rsB_Inv_refl _, rfl⟩

/-! ### The run of a `WFReg` register -/

/-- `PP.A4e.final_mid` with the invariant `rsB_Inv R0` carried to the last stable register. -/
theorem rsB_final_mid (par : PP.RegParams) (k : ℕ) (o : PP.Oracle) (R0 : PP.Reg)
    {R : PP.Reg} {pre : List PP.Event} {R' : PP.Reg} {log : List PP.Event}
    (T : PP.A1Total.Trace par k o R pre R' log) (hI : rsB_Inv R0 R) :
    ∃ (mid evsc : List PP.Event) (Rl : PP.Reg) (evs2 : List PP.Event),
      log = pre ++ mid ++ evsc ++ evs2 ∧ (∀ e ∈ mid, ∀ C B S, e ≠ PP.Event.birth C B S) ∧
      (∀ e ∈ evsc, ∃ x y, e = PP.Event.stable x y) ∧ rsB_Inv R0 Rl ∧
      PP.WFReg par k Rl ∧ Rl.Stable (par.cfg k) ∧ Rl.round (par.cfg k) o = .done R' evs2 := by
  induction T with
  | done R pre evsc R1 R2 evs2 t hW hS hr =>
    exact ⟨[], evsc, R1, evs2, by simp, by simp, t.stable_events, rsB_Inv_coTrace R0 t hI, hW,
      hS, hr⟩
  | next R pre evsc R1 R3 ev R' log t hW hS hr rest ih =>
    have h3 : rsB_Inv R0 R3 := rsB_Inv_next _ o hr (rsB_Inv_coTrace R0 t hI)
    obtain ⟨mid, evsc', Rl, evs2, hlog, hnb, hst, h1, h4, h5, h6⟩ := ih h3
    refine ⟨evsc ++ [ev] ++ mid, evsc', Rl, evs2, by rw [hlog]; simp, ?_, hst, h1, h4, h5, h6⟩
    intro e he C B S
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with (he | he) | he
    · obtain ⟨x, y, rfl⟩ := t.stable_events e he
      simp
    · subst he; exact PP.A4e.next_not_birth _ o R1 R3 _ hr C B S
    · exact hnb e he C B S

theorem rsB_births_nil (l : List PP.Event) (h : ∀ e ∈ l, ∀ C B S, e ≠ PP.Event.birth C B S) :
    births l = [] := by
  rw [births, List.filterMap_eq_nil_iff]
  intro e he
  cases e with
  | birth C B S => exact absurd rfl (h _ he C B S)
  | _ => rfl

/-- **The step of a `WFReg par k` register**: the last round is the commit of a list `cs` from a
stable `WFReg` register `Rl` with the cells and cores of `R`, admissible oracles, waiting intervals
containing waiting intervals after G1; the births of the log are those of `cs`. -/
theorem rsB_wf (par : PP.RegParams) (k : ℕ) (o : PP.Oracle) (R : PP.Reg)
    (hWF : PP.WFReg par k R) (hO : o.Admissible (par.cfg k) R) :
    ∃ (Rl : PP.Reg) (cs : List (PP.Iv × PP.Iv)),
      PP.WFReg par k Rl ∧ Rl.Stable (par.cfg k) ∧ o.Admissible (par.cfg k) Rl ∧
      rsB_Inv (R.g1 (par.cfg k) o.seeds) Rl ∧
      Rl.round (par.cfg k) o = .done (PP.strongRegLog (par.cfg k) o R).1
        (cs.map (fun q => PP.Event.birth q.1 q.2 (o.guard q.2))) ∧
      births (PP.strongRegLog (par.cfg k) o R).2 = cs.map (fun q => (q.1, q.2, o.guard q.2)) ∧
      (PP.strongRegLog (par.cfg k) o R).1 = (PP.Reg.commitAll (par.cfg k) o Rl cs).1 ∧
      (∀ q ∈ cs, Rl.cand (par.cfg k) q.1 = .ok q.2 ∧ ∃ w ∈ Rl.waiting, w.iv = q.1) ∧
      cs.Pairwise (fun q q' => ¬ q.2.gap q'.2 ≤ (par.cfg k).sep (par.cfg k).a) := by
  obtain ⟨R', log, _, _, hL, T⟩ := PP.A1Total.strong_trace par k R o hWF hO
  obtain ⟨mid, evsc, Rl, evs2, hlog, hnb, hst, hI, hW, hS, hr⟩ :=
    rsB_final_mid par k o _ T (rsB_Inv_refl _)
  have hO' : o.Admissible (par.cfg k) Rl := PP.A1Total.adm_of_cells (par.cfg k) R Rl o hO hI.1
  rw [hL]
  have hbl : births log = births evs2 := by
    rw [hlog, rsB_births_append, rsB_births_append, rsB_births_append,
      rsB_births_nil mid hnb, rsB_births_nil evsc (by
        intro e he C B S h; obtain ⟨x, y, rfl⟩ := hst e he; cases h)]
    simp [births]
  rcases PP.A4d.commit_data (par.cfg k) o Rl R' evs2 hr with ⟨_, hR, he⟩ |
    ⟨cs, hR, he, hPQ, hpw⟩
  · refine ⟨Rl, [], hW, hS, hO', hI, by rw [hr, he]; rfl, by rw [hbl, he]; rfl,
      by rw [hR]; rfl, by simp, List.Pairwise.nil⟩
  · refine ⟨Rl, cs, hW, hS, hO', hI, by rw [hr, he], by rw [hbl, he, rsB_births_map], hR, hPQ,
      hpw⟩

/-! ## Generic facts -/

section Gen
variable (c : PP.StepCfg) (o : PP.Oracle) (R : PP.Reg)

/-- B-2. An old stored cell stays or lies in the guard of a birth. -/
theorem gen_cells_old : ∀ d ∈ R.cells,
    d ∈ (PP.strongRegLog c o R).1.cells ∨ ∃ e ∈ births (PP.strongRegLog c o R).2, d.Sub e.2.2 := by
  intro d hd
  obtain ⟨Rl, pre, cs, hlog, ⟨hc, -, -, -⟩, hR⟩ := rsB_gen c o R
  rw [hR, hlog]
  have hd' : d ∈ Rl.cells := by rw [hc]; exact hd
  rcases rsB_commit_cells_old c o cs Rl d hd' with h | ⟨q, hq, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨_, (rsB_mem_births o pre cs _).mpr (Or.inr ⟨q, hq, rfl⟩), h⟩

/-- B-3. An old core stays or lies in the quantum interval of a birth. -/
theorem gen_cores_old : ∀ Pc ∈ R.cores,
    Pc ∈ (PP.strongRegLog c o R).1.cores ∨
      ∃ e ∈ births (PP.strongRegLog c o R).2, Pc.iv.Sub e.2.1 := by
  intro Pc hPc
  obtain ⟨Rl, pre, cs, hlog, ⟨-, hco, -, -⟩, hR⟩ := rsB_gen c o R
  rw [hR, hlog]
  have hP' : Pc ∈ Rl.cores := by rw [hco]; exact hPc
  rcases rsB_commit_cores_old c o cs Rl Pc hP' with h | ⟨q, hq, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨_, (rsB_mem_births o pre cs _).mpr (Or.inr ⟨q, hq, rfl⟩), h⟩

/-- B-4. Every waiting interval after the step contains an old waiting interval or the interval of
a nonzero seed. -/
theorem gen_waiting : ∀ w ∈ (PP.strongRegLog c o R).1.waiting,
    (∃ w0 ∈ R.waiting, w0.iv.Sub w.iv) ∨ ∃ s ∈ o.seeds, s.nz = true ∧ s.iv.Sub w.iv := by
  intro w hw
  obtain ⟨Rl, pre, cs, -, ⟨-, -, -, hcov⟩, hR⟩ := rsB_gen c o R
  rw [hR, PP.A4d.mem_waiting_iff] at hw
  obtain ⟨w1, hw1, hs⟩ := hcov w hw.1
  rcases rsB_g1_waiting c R o.seeds w1 hw1 with h | ⟨s, hs', hnz, hiv⟩
  · exact Or.inl ⟨w1, h, hs⟩
  · exact Or.inr ⟨s, hs', hnz, hiv ▸ hs⟩

/-- B-5. An origin (old, or of a seed) whose interval lies in no committed `C` is unchanged. -/
theorem gen_origins :
    ∀ e0 ∈ R.origins ++ o.seeds.map (fun s => (⟨s.iv, s.n, true, s.nz⟩ : PP.Origin)),
      (∀ e ∈ births (PP.strongRegLog c o R).2, ¬ e0.iv.Sub e.1) →
      e0 ∈ (PP.strongRegLog c o R).1.origins := by
  intro e0 he0 hn
  obtain ⟨Rl, pre, cs, hlog, ⟨-, -, hor, -⟩, hR⟩ := rsB_gen c o R
  rw [hlog] at hn
  rw [hR, PP.A4c.commitAll_origins, hor]
  have hnc : ¬ (cs.any (fun q => decide (e0.iv.Sub q.1)) = true) := by
    simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and]
    intro q hq hs
    exact hn _ ((rsB_mem_births o pre cs _).mpr (Or.inr ⟨q, hq, rfl⟩)) hs
  refine List.mem_map.mpr ⟨e0, he0, ?_⟩
  simp only [Bool.not_eq_true] at hnc
  simp [hnc]

end Gen

/-! ## The first clock -/

/-- B-6. **The first clock**: from the empty register the step (G1, G2; nothing is eligible since
every requirement is `b = par.a 1 > par.a 0 = a`) makes no birth and gives `WFReg par 0`. No
hypothesis on the oracle. -/
theorem first_clock (par : PP.RegParams) (o : PP.Oracle) :
    PP.WFReg par 0 (PP.strongRegLog (cfg par 0) o emptyReg).1 ∧
      births (PP.strongRegLog (cfg par 0) o emptyReg).2 = [] := by
  set c := cfg par 0 with hc
  set R0 := emptyReg.g1 c o.seeds with hR0
  have hab : par.a 0 < c.b := PP.A4a.a_lt_succ par 0
  -- the register after G1: no core, no cell, every waiting mass `≥ b > a`
  have hP0 : PP.A4a.WFPre par 0 R0 ∧ R0.cores = [] ∧ R0.cells = [] := by
    have hcores : R0.cores = [] := rfl
    have hwait : ∀ w ∈ R0.waiting, w.req = c.b := by
      intro w hw
      simp only [hR0, PP.Reg.g1, emptyReg, List.nil_append, List.mem_map] at hw
      obtain ⟨I, _, rfl⟩ := hw
      rfl
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hcores, rfl⟩
    · simp [PP.Reg.K1, hcores]
    · simp [PP.Reg.K2, hR0, PP.Reg.g1, emptyReg]
    · simp [PP.Reg.K3, hcores]
    · intro w _ P hP; simp [hcores] at hP
    · simp [PP.Reg.K5, hcores]
    · simp [PP.Reg.TagSched, hcores]
    · intro w hw
      have h1 := hwait w hw
      have h2 : w.req ≤ w.mass := le_max_right _ _
      omega
    · simp [hR0, PP.Reg.g1, emptyReg]
    · intro e he hl hnz
      simp only [hR0, PP.Reg.g1, emptyReg, List.nil_append, List.mem_map] at he
      obtain ⟨s, hs, rfl⟩ := he
      refine ⟨⟨s.iv, c.b⟩, ?_, ⟨le_rfl, le_rfl⟩⟩
      simp only [hR0, PP.Reg.g1, emptyReg, List.nil_append]
      refine List.mem_map.mpr ⟨s.iv, ?_, rfl⟩
      rw [PP.A4a.mem_dedup]
      exact Or.inr (List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, hnz⟩, rfl⟩)
  -- G2 keeps this
  have hind : ∀ (R : PP.Reg) (x y : PP.Obj),
      (PP.A4a.WFPre par 0 R ∧ R.cores = [] ∧ R.cells = []) → R.findPair c = some (x, y) →
      (PP.A4a.WFPre par 0 (R.merge (x.iv.hull y.iv)) ∧ (R.merge (x.iv.hull y.iv)).cores = [] ∧
        (R.merge (x.iv.hull y.iv)).cells = []) := by
    intro R x y ⟨hP, hco, hce⟩ hf
    obtain ⟨hx, hy⟩ := PP.A1Fuel.findPair_mem c R x y hf
    obtain ⟨_, hw, _⟩ := PP.A1Fuel.findPair_spec c R x y hf
    refine ⟨PP.A4a.wfPre_merge par 0 R _ hP ?_ (PP.A4a.obj_wait_sub R x y hx hy hw), hco, hce⟩
    intro P hP; simp [hco] at hP
  obtain ⟨⟨R1, evs⟩, hco⟩ :=
    Option.isSome_iff_exists.mp (PP.A1Fuel.coalesce_fuel c R0 R0.opCount le_rfl)
  obtain ⟨hP1, -, -⟩ := rsB_coalesce_ind c _ hind _ R0 R1 evs hP0 hco
  have hS1 : R1.Stable c := PP.A6_coalesce_stable c _ R0 R1 evs hco
  have hW1 : PP.WFReg par 0 R1 := PP.A4a.wfReg_of_pre_stable par 0 c R1 hP1 hS1
  have hev := (PP.A1Fuel.coalesce_events c _ R0 R1 evs hco).2
  -- nothing is eligible
  have hE : R1.eligible c = [] := by
    have hf : R1.waiting.filter (fun w => decide (w.mass ≤ c.a)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro w hw
      have := hW1.w w hw
      have ha : c.a = par.a 0 := rfl
      simp only [decide_eq_true_eq, not_le]
      omega
    unfold PP.Reg.eligible
    simp only [hf]
    rfl
  have hr : R1.round c o = .done R1 [] := by
    unfold PP.Reg.round
    simp [hE]
  have hres : PP.strongRegResult c o emptyReg = .done R1 ([] ++ evs ++ []) := by
    unfold PP.strongRegResult PP.fuelBound
    rw [← hR0]
    simp only [PP.runFuel, hco, hr]
  have hlog : PP.strongRegLog c o emptyReg = (R1, [] ++ evs ++ []) := by
    unfold PP.strongRegLog; rw [hres]
  rw [hlog]
  refine ⟨hW1, ?_⟩
  simp only [List.nil_append, List.append_nil]
  apply rsB_births_nil
  intro e he C B S h
  obtain ⟨x, y, rfl⟩ := hev e he
  cases h

/-! ## Births of a step of `WFReg par k` -/

section Births
variable (par : PP.RegParams) (k : ℕ) (o : PP.Oracle) (R : PP.Reg)
  (hWF : PP.WFReg par k R) (hO : o.Admissible (par.cfg k) R)
include hWF hO

/-- B-7. `C ⊆ B ⊆ S` and `S = guard B`. -/
theorem birth_sub : ∀ e ∈ births (PP.strongRegLog (par.cfg k) o R).2,
    e.1.Sub e.2.1 ∧ e.2.1.Sub e.2.2 ∧ e.2.2 = o.guard e.2.1 := by
  obtain ⟨Rl, cs, hW, -, hO', -, -, hb, -, hPQ, hpw⟩ := rsB_wf par k o R hWF hO
  have hg := PP.A4d.commit_guards par k Rl hW o hO' cs hPQ hpw
  intro e he
  rw [hb] at he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  exact ⟨PP.A2b.cand_contains par k Rl hW q.1 q.2 (hPQ q hq).1, (hg.1 q hq).1, rfl⟩

/-- B-8. `B` contains the initial collar of `C` (the closure only extends it). -/
theorem birth_collar : ∀ e ∈ births (PP.strongRegLog (par.cfg k) o R).2,
    (PP.preimage R.cells e.1 (par.cfg k).collar).Sub e.2.1 := by
  obtain ⟨Rl, cs, hW, -, -, hI, -, hb, -, hPQ, -⟩ := rsB_wf par k o R hWF hO
  intro e he
  rw [hb] at he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  have hc : Rl.cells = R.cells := hI.1
  have h := (hPQ q hq).1
  have hcore : ∀ P ∈ Rl.cores, Rl.NoCut P.iv := fun P hP => PP.A2_core_noCut par Rl hW.k1 P hP
  have hs := PP.A2.closureLoop_spec (par.cfg k) Rl
    (PP.sortIvs ((Rl.waiting.filter (fun w => decide (w.iv ≠ q.1))).map PP.Wait.iv))
    (PP.preimage Rl.cells q.1 (par.cfg k).collar) hcore Rl.cores.length
    (PP.preimage Rl.cells q.1 (par.cfg k).collar) none none (by simp) (by simp)
  have hu := PP.unionOfCells_preimage Rl.cells hW.cells_disjoint q.1 (par.cfg k).collar
  have hB0 : Rl.NoCut (PP.preimage Rl.cells q.1 (par.cfg k).collar) :=
    PP.A2.A2_unionOfCells_noCut' Rl hW.k2 _ hu.1
  unfold PP.Reg.cand at h
  dsimp only at h
  rw [← hc]
  exact (hs.2 q.2 h hB0).1

/-- B-9. The guards of the births are pairwise disjoint (3.a.5). -/
theorem birth_guards : (births (PP.strongRegLog (par.cfg k) o R).2).Pairwise
    (fun e e' => ¬ e.2.2.Meets e'.2.2) := by
  obtain ⟨Rl, cs, hW, -, hO', -, -, hb, -, hPQ, hpw⟩ := rsB_wf par k o R hWF hO
  have hg := (PP.A4d.commit_guards par k Rl hW o hO' cs hPQ hpw).2.1
  rw [hb, List.pairwise_map]
  rw [List.pairwise_map] at hg
  exact hg

/-- B-10. A quantum interval cuts no core ((K4), A2). -/
theorem birth_noCut : ∀ e ∈ births (PP.strongRegLog (par.cfg k) o R).2,
    ∀ Pc ∈ R.cores, Pc.iv.Meets e.2.1 → Pc.iv.Sub e.2.1 := by
  obtain ⟨Rl, cs, hW, -, -, hI, -, hb, -, hPQ, -⟩ := rsB_wf par k o R hWF hO
  intro e he Pc hPc hm
  rw [hb] at he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  obtain ⟨h, w, hw, hwq⟩ := hPQ q hq
  have hco : Rl.cores = R.cores := hI.2.1
  rw [← hwq] at h
  exact PP.A2_cand_noCut par k Rl hW w hw q.2 h Pc (hco ▸ hPc) hm

/-- B-11. A2b: a core whose frozen guard meets a quantum interval lies in it. -/
theorem birth_a2b : ∀ e ∈ births (PP.strongRegLog (par.cfg k) o R).2,
    ∀ Pc ∈ R.cores, Pc.guard.Meets e.2.1 → Pc.iv.Sub e.2.1 := by
  obtain ⟨Rl, cs, hW, hS, hO', hI, hr, hb, -, -, -⟩ := rsB_wf par k o R hWF hO
  intro e he Pc hPc hm
  rw [hb] at he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  have hco : Rl.cores = R.cores := hI.2.1
  exact PP.A2b.commit_core_of_guard_meets par k Rl o hW hS hO' _ _ hr q.1 q.2 (o.guard q.2)
    (List.mem_map.mpr ⟨q, hq, rfl⟩) Pc (hco ▸ hPc) hm

/-- B-12. The guard of a birth is a stored cell after the step. -/
theorem birth_cells : ∀ e ∈ births (PP.strongRegLog (par.cfg k) o R).2,
    e.2.2 ∈ (PP.strongRegLog (par.cfg k) o R).1.cells := by
  obtain ⟨Rl, cs, hW, -, hO', -, -, hb, hR, hPQ, hpw⟩ := rsB_wf par k o R hWF hO
  have hg := (PP.A4d.commit_guards par k Rl hW o hO' cs hPQ hpw).2.1
  intro e he
  rw [hb] at he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  rw [hR, PP.A4d.mem_cells_iff _ o Rl cs hg]
  exact Or.inr ⟨q, hq, rfl⟩

/-- B-13. The core of a birth is a core after the step. -/
theorem birth_cores : ∀ e ∈ births (PP.strongRegLog (par.cfg k) o R).2,
    (⟨e.2.1, (par.cfg k).a, e.2.2⟩ : PP.Core) ∈ (PP.strongRegLog (par.cfg k) o R).1.cores := by
  obtain ⟨Rl, cs, hW, -, hO', -, -, hb, hR, hPQ, hpw⟩ := rsB_wf par k o R hWF hO
  have hg := (PP.A4d.commit_guards par k Rl hW o hO' cs hPQ hpw).2.2.1
  intro e he
  rw [hb] at he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  rw [hR, PP.A4d.mem_cores_iff _ o Rl cs hg]
  exact Or.inr ⟨q, hq, rfl⟩

/-- B-14. A committed `C` contains an old waiting interval or the interval of a nonzero seed. -/
theorem birth_wait : ∀ e ∈ births (PP.strongRegLog (par.cfg k) o R).2,
    (∃ w0 ∈ R.waiting, w0.iv.Sub e.1) ∨ ∃ s ∈ o.seeds, s.nz = true ∧ s.iv.Sub e.1 := by
  obtain ⟨Rl, cs, -, -, -, hI, -, hb, -, hPQ, -⟩ := rsB_wf par k o R hWF hO
  intro e he
  rw [hb] at he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  obtain ⟨w, hw, hwq⟩ := (hPQ q hq).2
  obtain ⟨w1, hw1, hs⟩ := hI.2.2.2 w hw
  rw [hwq] at hs
  rcases rsB_g1_waiting _ R o.seeds w1 hw1 with h | ⟨s, hs', hnz, hiv⟩
  · exact Or.inl ⟨w1, h, hs⟩
  · exact Or.inr ⟨s, hs', hnz, hiv ▸ hs⟩

end Births

/-! ## The facts of one step, for the configuration of PX clock `k` -/

/-- What the operator side reads of the register step at PX clock `k`. -/
structure StepFacts (par : PP.RegParams) (k : ℕ) (o : PP.Oracle) (R : PP.Reg) : Prop where
  wf : RegInv par (k + 1) (PP.strongRegLog (cfg par k) o R).1
  sub : ∀ e ∈ births (PP.strongRegLog (cfg par k) o R).2,
    e.1.Sub e.2.1 ∧ e.2.1.Sub e.2.2 ∧ e.2.2 = o.guard e.2.1
  collar : ∀ e ∈ births (PP.strongRegLog (cfg par k) o R).2,
    (PP.preimage R.cells e.1 (cfg par k).collar).Sub e.2.1
  guards : (births (PP.strongRegLog (cfg par k) o R).2).Pairwise
    (fun e e' => ¬ e.2.2.Meets e'.2.2)
  noCut : ∀ e ∈ births (PP.strongRegLog (cfg par k) o R).2,
    ∀ Pc ∈ R.cores, Pc.iv.Meets e.2.1 → Pc.iv.Sub e.2.1
  a2b : ∀ e ∈ births (PP.strongRegLog (cfg par k) o R).2,
    ∀ Pc ∈ R.cores, Pc.guard.Meets e.2.1 → Pc.iv.Sub e.2.1
  cells : ∀ e ∈ births (PP.strongRegLog (cfg par k) o R).2,
    e.2.2 ∈ (PP.strongRegLog (cfg par k) o R).1.cells
  cores : ∀ e ∈ births (PP.strongRegLog (cfg par k) o R).2,
    (⟨e.2.1, (cfg par k).a, e.2.2⟩ : PP.Core) ∈ (PP.strongRegLog (cfg par k) o R).1.cores
  wait : ∀ e ∈ births (PP.strongRegLog (cfg par k) o R).2,
    (∃ w0 ∈ R.waiting, w0.iv.Sub e.1) ∨ ∃ s ∈ o.seeds, s.nz = true ∧ s.iv.Sub e.1

/-- **The facts of one step** (proved from B-6 … B-14 and Theorem K of `PP`). -/
theorem stepFacts (par : PP.RegParams) (k : ℕ) (o : PP.Oracle) (R : PP.Reg)
    (hR : RegInv par k R) (hO : o.Admissible (cfg par k) R) : StepFacts par k o R := by
  cases k with
  | zero =>
    have hR' : R = emptyReg := hR
    subst hR'
    obtain ⟨hwf, hb⟩ := first_clock par o
    refine ⟨hwf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hb] <;> simp
  | succ k =>
    have hWF : PP.WFReg par k R := hR
    have hO' : o.Admissible (par.cfg k) R := hO
    exact
      { wf := PP.A4_theoremK par k R o hWF hO'
        sub := birth_sub par k o R hWF hO'
        collar := birth_collar par k o R hWF hO'
        guards := birth_guards par k o R hWF hO'
        noCut := birth_noCut par k o R hWF hO'
        a2b := birth_a2b par k o R hWF hO'
        cells := birth_cells par k o R hWF hO'
        cores := birth_cores par k o R hWF hO'
        wait := birth_wait par k o R hWF hO' }

end PX.RS
