import imbrie.I1Geom
import imbrie.PPA6

/-!
# I1Hist: histories of the register run (tier 1 of the formal run, register side)

Source: `imbrie/formal_run.md` Definitions 2.1 (history), 2.3 (formal register) and §11, tier L1,
first two items; brief FR12 (`imbrie/fables_opinion.md` §293.3 item 2). LEAN-act: the register is the
one of the Lean step (`PP.Reg`, `PP.strongRegLog`), not an abstraction of it.

**Rebased on the maintainer's formal run `FH*`** (rebase R1, `I1FH_rebase_log.md`): the notions of this
file ARE upstream's, by definition: `Hist` is `PX.FH.Hist`, `rawBirths` is `PX.FH.birthsOf`, `births k`
is `PX.FH.atClock k ∘ PX.FH.birthsOf`, `Ordered` is `PX.FH.Hist.Ordered`, and the history of a register
run `runHist` is `PX.FH.histOf` of its logs.

* `regRun par o R0` is the register run from `R0` driven by the oracles `o j` of `Strong_j`
  (`regRun (j+1) = PP.strongReg (par.cfg j) (o j) (regRun j)`); `runHist par o R0 n` its history
  (the births of the steps `0, …, n-1`, the births of step `j` with clock `j`).
* What stays the round's: `strongRegLog_spec` (the shape of the log of one step: events that are not
  births, then the births of the commit of a register with the cells and cores of the start; upstream
  states only the `(cells, cores)` identity), and `fReg_waiting`, `fReg_origins` (the formal register
  has no waiting object and no origin).

What the paper supplies as hypotheses: nothing (the identity is unconditional). Non-degenerate
instances: `I1HistEx.lean`.
-/

set_option autoImplicit false

namespace I1Hist

open PP I1Geom

/-! ## Histories and the births of a log -/

/-- A history: **upstream's** `PX.FH.Hist`, a list of birth records (`formal_run.md` Definition 2.1). The
clock of a record is the register clock: `β.k = j` for a commit of `Strong_j` (configuration
`par.cfg j`). -/
abbrev Hist := PX.FH.Hist

/-- The births `(C, B, S)` of a log, in log order: **upstream's** `PX.FH.birthsOf` (the body of
`PX.RS.births`). -/
abbrev rawBirths (log : List Event) : List (Iv × Iv × Iv) := PX.FH.birthsOf log

/-- The birth records of a log of the step of clock `k`: **upstream's** `PX.FH.atClock k` of the births. -/
def births (k : ℕ) (log : List Event) : Hist := PX.FH.atClock k (PX.FH.birthsOf log)

/-- The order of `formal_run.md` Definition 2.1: **upstream's** `PX.FH.Hist.Ordered` (clocks
nondecreasing along the list, the records of one clock in strict endpoint order of `C`). A history in
this order is determined by its set of records. (`I1Geom.Adm` asks for nondecreasing clocks and no
repetition only.) -/
def Ordered (H : Hist) : Prop := PX.FH.Hist.Ordered H

theorem Ordered.sorted {H : Hist} (h : Ordered H) : H.Pairwise (fun β β' => β.k ≤ β'.k) :=
  List.Pairwise.imp (fun {β β'} hh => by rcases hh with hh | ⟨hh, _⟩ <;> omega) h

theorem Ordered.nodup {H : Hist} (h : Ordered H) : H.Nodup :=
  List.Pairwise.imp (fun {β β'} hh heq => by
    subst heq
    rcases hh with hh | ⟨_, hh⟩
    · omega
    · simp [Iv.lexLT] at hh) h

theorem births_eq_map (k : ℕ) (log : List Event) :
    births k log = (rawBirths log).map (fun e => ⟨k, e.1, e.2.1, e.2.2⟩) := rfl

/-! ## The commit of a list of records on the fields `cells`, `cores` -/

theorem fReg_waiting' (par : RegParams) : ∀ (t : Hist) (R : Reg), R.waiting = [] →
    (t.foldl (commitRec par) R).waiting = [] := by
  intro t
  induction t with
  | nil => intro R h; exact h
  | cons x t ih =>
    intro R h
    rw [List.foldl_cons]
    refine ih _ ?_
    show R.waiting.filter (fun w => decide (w.iv ≠ x.C)) = []
    rw [h]
    rfl

theorem fold_origins (par : RegParams) : ∀ (t : Hist) (R : Reg), R.origins = [] →
    (t.foldl (commitRec par) R).origins = [] := by
  intro t
  induction t with
  | nil => intro R h; exact h
  | cons x t ih =>
    intro R h
    rw [List.foldl_cons]
    refine ih _ ?_
    show R.origins.map (fun o => if o.iv.Sub x.C then { o with live := false } else o) = []
    rw [h]
    rfl

/-- The formal register has no waiting object (proved here independently of `I1Geom`). -/
theorem fReg_waiting (par : RegParams) (H : Hist) (k : ℕ) : (fReg par H k).waiting = [] :=
  fReg_waiting' par _ reg0 rfl

/-- The formal register has no origin. -/
theorem fReg_origins (par : RegParams) (H : Hist) (k : ℕ) : (fReg par H k).origins = [] :=
  fold_origins par _ reg0 rfl

/-! ## One step of the register: the fields `cells`, `cores` change only by the births -/

/-- G2 changes neither cells nor cores, and logs no birth. -/
theorem coalesce_fields (c : StepCfg) (f : ℕ) : ∀ (R R1 : Reg) (evs : List Event),
    R.coalesce c f = some (R1, evs) →
      R1.cells = R.cells ∧ R1.cores = R.cores ∧ ∀ e ∈ evs, e.isBirth = false := by
  induction f with
  | zero =>
    intro R R1 evs h
    unfold Reg.coalesce at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, fun e he => absurd he List.not_mem_nil⟩
    · cases h
  | succ f ih =>
    intro R R1 evs h
    unfold Reg.coalesce at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, fun e he => absurd he List.not_mem_nil⟩
    · rename_i x y hf
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨R2, ev2⟩, h2, h3⟩ := h
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      obtain ⟨i1, i2, i3⟩ := ih _ _ _ h2
      refine ⟨i1, i2, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rfl
      · exact i3 e he

/-- A round that is not the last changes neither cells nor cores, and its event is not a birth. -/
theorem next_fields (c : StepCfg) (o : Oracle) (R R' : Reg) (ev : Event)
    (h : R.round c o = .next R' ev) :
    R'.cells = R.cells ∧ R'.cores = R.cores ∧ ev.isBirth = false := by
  obtain ⟨h1, h2, _⟩ := A6_stop_only_merge c o R R' ev h
  refine ⟨h2, h1, ?_⟩
  rcases A6.round_next_cases c o R R' ev h with hs | ⟨_, _, _, _, _, _, hev⟩ |
    ⟨_, _, _, _, _, _, hev⟩
  · obtain ⟨_, _, h3⟩ := A6.scanC_stop c R _ [] R' ev hs
    cases ev <;> simp_all [Event.isStop, Event.isBirth]
  · rw [hev]; rfl
  · rw [hev]; rfl

/-- **The run loop.** A run of `runFuel` that ends ends with a commit: the log is the log so far,
events that are not births, and the births of the candidates `cs` committed from a register `Rl`
with the cells and the cores of the start. -/
theorem runFuel_spec (c : StepCfg) (o : Oracle) : ∀ (f : ℕ) (R : Reg) (log : List Event)
    (R' : Reg) (log' : List Event), runFuel c o f R log = .done R' log' →
    ∃ (Rl : Reg) (mid : List Event) (cs : List (Iv × Iv)),
      log' = log ++ mid ++ cs.map (fun q => Event.birth q.1 q.2 (o.guard q.2)) ∧
      (∀ e ∈ mid, e.isBirth = false) ∧ Rl.cells = R.cells ∧ Rl.cores = R.cores ∧
      R' = (Reg.commitAll c o Rl cs).1 := by
  intro f
  induction f with
  | zero => intro R log R' log' h; simp [runFuel] at h
  | succ f ih =>
    intro R log R' log' h
    rcases hc : R.coalesce c R.opCount with _ | ⟨R1, evs⟩
    · simp [runFuel, hc] at h
    · obtain ⟨c1, c2, c3⟩ := coalesce_fields c _ R R1 evs hc
      cases hr : R1.round c o with
      | stuck => simp [runFuel, hc, hr] at h
      | done R2 evs2 =>
        simp only [runFuel, hc, hr, Result.done.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rcases A6.round_done_cases c o R1 R2 evs2 hr with ⟨_, hR, hev⟩ | ⟨cs, _, _, _, hR, hev⟩
        · exact ⟨R1, evs, [], by simp [hev], c3, c1, c2, hR⟩
        · exact ⟨R1, evs, cs, by rw [hev], c3, c1, c2, hR⟩
      | next R3 ev =>
        simp only [runFuel, hc, hr] at h
        obtain ⟨n1, n2, n3⟩ := next_fields c o R1 R3 ev hr
        obtain ⟨Rl, mid, cs, hlog, hmid, hcl, hco, hR'⟩ := ih R3 _ R' log' h
        refine ⟨Rl, evs ++ [ev] ++ mid, cs, ?_, ?_, by rw [hcl, n1, c1], by rw [hco, n2, c2], hR'⟩
        · rw [hlog]; simp
        · intro e he
          simp only [List.mem_append, List.mem_singleton] at he
          rcases he with (he | he) | he
          · exact c3 e he
          · rw [he]; exact n3
          · exact hmid e he

/-- **The step.** For every configuration, oracle and register: the log of `strongRegLog` is a list
of events that are not births followed by the births of the candidates `cs`, and the register
after the step is the commit of `cs` on a register `Rl` with the cells and the cores of `R`. -/
theorem strongRegLog_spec (c : StepCfg) (o : Oracle) (R : Reg) :
    ∃ (Rl : Reg) (mid : List Event) (cs : List (Iv × Iv)),
      (strongRegLog c o R).2 = mid ++ cs.map (fun q => Event.birth q.1 q.2 (o.guard q.2)) ∧
      (∀ e ∈ mid, e.isBirth = false) ∧ Rl.cells = R.cells ∧ Rl.cores = R.cores ∧
      (strongRegLog c o R).1 = (Reg.commitAll c o Rl cs).1 := by
  unfold strongRegLog
  cases hres : strongRegResult c o R with
  | done R' log =>
    unfold strongRegResult at hres
    obtain ⟨Rl, mid, cs, hlog, hmid, hcl, hco, hR'⟩ := runFuel_spec c o _ _ _ _ _ hres
    exact ⟨Rl, mid, cs, by simpa using hlog, hmid, hcl, hco, hR'⟩
  | outOfFuel => exact ⟨R.g1 c o.seeds, [], [], rfl, by simp, rfl, rfl, rfl⟩
  | stuck => exact ⟨R.g1 c o.seeds, [], [], rfl, by simp, rfl, rfl, rfl⟩

/-! ## The register run and its history -/

/-- The register run from `R0`: step `j` is `Strong_j` with the oracles `o j`. -/
noncomputable def regRun (par : RegParams) (o : ℕ → Oracle) (R0 : Reg) : ℕ → Reg
  | 0 => R0
  | j + 1 => strongReg (par.cfg j) (o j) (regRun par o R0 j)

/-- The birth records of step `j` of the run (clock `j`). -/
noncomputable def stepHist (par : RegParams) (o : ℕ → Oracle) (R0 : Reg) (j : ℕ) : Hist :=
  births j (strongRegLog (par.cfg j) (o j) (regRun par o R0 j)).2

/-- The history of the run after `n` steps: the births of the steps `0, …, n-1`; **upstream's**
`PX.FH.histOf` of the logs of the run (so `runHist (j+1) = runHist j ++ stepHist j` by definition). -/
noncomputable def runHist (par : RegParams) (o : ℕ → Oracle) (R0 : Reg) (n : ℕ) : Hist :=
  PX.FH.histOf (fun j => (strongRegLog (par.cfg j) (o j) (regRun par o R0 j)).2) n

section Run
variable (par : RegParams) (o : ℕ → Oracle) (R0 : Reg)

/-- Any sequence of registers produced by the register step is the register run (for the rule's
run: the second component of `RP.runStW`). -/
theorem regRun_unique (Rg : ℕ → Reg) (h0 : Rg 0 = R0)
    (hs : ∀ j, Rg (j + 1) = (strongRegLog (par.cfg j) (o j) (Rg j)).1) :
    ∀ j, Rg j = regRun par o R0 j := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih => rw [hs j, ih]; rfl

end Run

end I1Hist
