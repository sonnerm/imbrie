import imbrie.RSReg
import imbrie.FHTier1Aux

/-! # FH · tier 1: the frozen statements (`FH_workorder.md` items T1-1 … T1-6)

`formal_run.md` §11 L1. Statements are frozen; a prover changes no statement (stop on a false item
with a counterexample, `FH_log.md`). All proved: T1-1, T1-2 by the designer, T1-3 … T1-6 by
the tier-1 prover (helpers in `FHTier1Aux`).

* **T1-1** `strongRegLog_cc`: the `(cells, cores)` of the register after a step is the start's,
  acted on by the births of the log. Unconditional (no `WFReg`, no admissible oracle): cells and
  cores change only in G6, and the fallback of `strongRegLog` has no birth.
* **T1-2** `run_cc`: along any sequence of register steps, `(cells, cores)` at step `n` is the
  formal register of the history of the run (`fRegFrom`, from the start's `(cells, cores)`).
* **T1-3** `step_recOK`: the births of one step of a `WFReg` register with admissible oracles
  satisfy the clauses (A0)–(A5) against the register before the step, (A4) and the order.
* **T1-4** `run_adm`: **Proposition Ad, tier 1**: the history of a run of `WFReg` registers with
  admissible oracles is admissible, relative to the oracles of the run.
* **T1-5** `adm_fk`, `adm_far`: `Adm → (K1)–(K5)` for `fReg` at every clock; every core current at
  a record's clock is inside its `B` or at `gap > ⌊A t^p⌋` (hence "no `B` cuts a core", (K4)).
* **T1-6** `restrict_mem_LAdm`: `Loc ⊆ LAdm` (Definition 7.2).
-/

set_option autoImplicit false

namespace PX.FH

open PP

/-! ## Helpers -/

/-- The action of a list of triples, tag `a`. -/
def stepCC (a : ℕ) (x : CC) (bs : List (Iv × Iv × Iv)) : CC :=
  bs.foldl (fun x b => commitCC a x b.2.1 b.2.2) x

theorem birthsOf_append (l1 l2 : List Event) : birthsOf (l1 ++ l2) = birthsOf l1 ++ birthsOf l2 := by
  simp [birthsOf, List.filterMap_append]

theorem cc_commitAll (c : StepCfg) (o : Oracle) (cs : List (Iv × Iv)) :
    ∀ R : Reg, Reg.cc (Reg.commitAll c o R cs).1 =
      stepCC c.a (Reg.cc R) (birthsOf (Reg.commitAll c o R cs).2) := by
  induction cs with
  | nil => intro R; rfl
  | cons q cs ih =>
    intro R
    have h := ih (Reg.commitOne c R q.1 q.2 (o.guard q.2))
    have e2 : (Reg.commitAll c o R (q :: cs)).2 =
        Event.birth q.1 q.2 (o.guard q.2) ::
          (Reg.commitAll c o (Reg.commitOne c R q.1 q.2 (o.guard q.2)) cs).2 := rfl
    have e1 : (Reg.commitAll c o R (q :: cs)).1 =
        (Reg.commitAll c o (Reg.commitOne c R q.1 q.2 (o.guard q.2)) cs).1 := rfl
    rw [e1, e2, h]
    rfl

theorem cc_coalesce (c : StepCfg) (f : ℕ) :
    ∀ (R R1 : Reg) (evs : List Event), R.coalesce c f = some (R1, evs) →
      Reg.cc R1 = Reg.cc R ∧ birthsOf evs = [] := by
  induction f with
  | zero =>
    intro R R1 evs h
    unfold Reg.coalesce at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    · cases h
  | succ f ih =>
    intro R R1 evs h
    unfold Reg.coalesce at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    · rename_i x y _
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨R2, ev2⟩, h2, h3⟩ := h
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      obtain ⟨h4, h5⟩ := ih _ _ _ h2
      refine ⟨h4.trans rfl, ?_⟩
      show birthsOf ([Event.stable x y] ++ ev2) = []
      rw [birthsOf_append, h5]
      rfl

theorem cc_runFuel (c : StepCfg) (o : Oracle) (f : ℕ) :
    ∀ (R : Reg) (log : List Event) (R' : Reg) (log' : List Event),
      runFuel c o f R log = .done R' log' →
      ∃ suf, log' = log ++ suf ∧ Reg.cc R' = stepCC c.a (Reg.cc R) (birthsOf suf) := by
  induction f with
  | zero => intro R log R' log' h; simp [runFuel] at h
  | succ f ih =>
    intro R log R' log' h
    rcases hc : R.coalesce c R.opCount with _ | ⟨R1, evs⟩
    · simp [runFuel, hc] at h
    · obtain ⟨hc1, hc2⟩ := cc_coalesce c _ R R1 evs hc
      cases hr : R1.round c o with
      | next R3 ev =>
        simp only [runFuel, hc, hr] at h
        obtain ⟨suf, hsuf, hcc⟩ := ih R3 _ R' log' h
        have h3 : Reg.cc R3 = Reg.cc R1 := by
          obtain ⟨e1, e2, -⟩ := A6_stop_only_merge c o R1 R3 ev hr
          simp [Reg.cc, e1, e2]
        have hev : birthsOf [ev] = [] := by
          have := A4e.next_not_birth c o R1 R3 ev hr
          cases ev with
          | birth C B S => exact absurd rfl (this C B S)
          | _ => rfl
        refine ⟨evs ++ [ev] ++ suf, by rw [hsuf]; simp, ?_⟩
        rw [hcc, h3, hc1, birthsOf_append, birthsOf_append, hc2, hev]
        rfl
      | done R2 evs2 =>
        simp only [runFuel, hc, hr, Result.done.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨evs ++ evs2, by simp, ?_⟩
        rw [birthsOf_append, hc2, List.nil_append, ← hc1]
        rcases A6.round_done_cases c o R1 R2 evs2 hr with ⟨-, rfl, rfl⟩ | ⟨cs, -, -, -, rfl, rfl⟩
        · rfl
        · exact cc_commitAll c o cs R1
      | stuck => simp [runFuel, hc, hr] at h

/-! ## T1-1, T1-2 (proved) -/

/-- **T1-1. The register identity of one step** (`formal_run.md` §11 L1: "`fReg` of the births of a
run of `strongReg` is the `(cells, cores)` part of the register"). -/
theorem strongRegLog_cc (c : StepCfg) (o : Oracle) (R : Reg) :
    Reg.cc (strongRegLog c o R).1 = stepCC c.a (Reg.cc R) (birthsOf (strongRegLog c o R).2) := by
  unfold strongRegLog
  split
  · rename_i R' log hd
    obtain ⟨suf, rfl, h⟩ := cc_runFuel c o _ _ [] R' log hd
    have e : Reg.cc (R.g1 c o.seeds) = Reg.cc R := rfl
    rw [e] at h
    exact h
  · rfl

theorem histOf_lt (logs : ℕ → List Event) (n : ℕ) : ∀ r ∈ histOf logs n, r.k < n := by
  induction n with
  | zero => intro r hr; simp [histOf] at hr
  | succ n ih =>
    intro r hr
    simp only [histOf, List.mem_append, atClock, List.mem_map] at hr
    rcases hr with hr | ⟨b, -, rfl⟩
    · exact Nat.lt_succ_of_lt (ih r hr)
    · exact Nat.lt_succ_self n

theorem applyRecs_append (a : ℕ → ℕ) (x : CC) (l1 l2 : Hist) :
    applyRecs a x (l1 ++ l2) = applyRecs a (applyRecs a x l1) l2 := by
  simp [applyRecs, List.foldl_append]

theorem applyRecs_atClock (a : ℕ → ℕ) (x : CC) (k : ℕ) (bs : List (Iv × Iv × Iv)) :
    applyRecs a x (atClock k bs) = stepCC (a k) x bs := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih => exact ih _

/-- **T1-2. The register identity along a run**: at step `n` the `(cells, cores)` of the register is
the formal register at clock `n` of the history of the run, from the start's `(cells, cores)`. -/
theorem run_cc (c : ℕ → StepCfg) (o : ℕ → Oracle) (R : ℕ → Reg)
    (hR : ∀ j, R (j + 1) = (strongRegLog (c j) (o j) (R j)).1) (n : ℕ) :
    Reg.cc (R n) = fRegFrom (fun j => (c j).a) (Reg.cc (R 0))
      (histOf (fun j => (strongRegLog (c j) (o j) (R j)).2) n) n := by
  have hb : ∀ m, (histOf (fun j => (strongRegLog (c j) (o j) (R j)).2) m).before m =
      histOf (fun j => (strongRegLog (c j) (o j) (R j)).2) m := fun m =>
    List.filter_eq_self.2 fun r hr => by simpa using histOf_lt _ m r hr
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold fRegFrom
    rw [hb, hR, strongRegLog_cc]
    unfold fRegFrom at ih
    rw [hb] at ih
    rw [ih]
    show _ = applyRecs _ _ (histOf _ n ++ atClock n _)
    rw [applyRecs_append, applyRecs_atClock]

/-! ## T1-3 … T1-6 (frozen statements, proved) -/

/-- **The closure loop of `Reg.cand` on its `ok` path is `closLoop`** (same fuel; tests (a), (b)
did not fire on the way). -/
theorem closureLoop_closLoop (c : StepCfg) (R : Reg) (others : List Iv) (B0 : Iv) :
    ∀ (f : ℕ) (B : Iv) (ll lr : Option Core) (B' : Iv),
      R.closureLoop c others B0 f B ll lr = .ok B' → closLoop c.sep R.cores f B = some B' := by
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
        · simp at h
        · rename_i hfc
          split at h
          · cases h
          · cases h
            unfold closLoop
            rw [hfc]
  | succ f ih =>
    intro B ll lr B' h
    unfold Reg.closureLoop at h
    split at h
    · cases h
    · split at h
      · dsimp only at h
        split at h <;> cases h
      · split at h
        · rename_i P hfc
          unfold closLoop
          rw [hfc]
          exact ih _ _ _ _ h
        · rename_i hfc
          split at h
          · cases h
          · cases h
            unfold closLoop
            rw [hfc]

theorem insertIv_nodup (x : Iv) (s : List Iv) (hx : x ∉ s) (hs : s.Nodup) :
    (insertIv x s).Nodup := by
  induction s with
  | nil => simp [insertIv]
  | cons y ys ih =>
    unfold insertIv
    split
    · exact List.nodup_cons.2 ⟨hx, hs⟩
    · have hy : y ∉ insertIv x ys := by
        rw [A6.mem_insertIv]
        rintro (h | h)
        · exact hx (by simp [h])
        · exact (List.nodup_cons.1 hs).1 h
      exact List.nodup_cons.2 ⟨hy, ih (fun h => hx (List.mem_cons_of_mem _ h)) (List.nodup_cons.1 hs).2⟩

theorem sortIvs_nodup (l : List Iv) (h : l.Nodup) : (sortIvs l).Nodup := by
  induction l with
  | nil => simp [sortIvs]
  | cons x l ih =>
    have e : sortIvs (x :: l) = insertIv x (sortIvs l) := rfl
    rw [e]
    refine insertIv_nodup x _ ?_ (ih (List.nodup_cons.1 h).2)
    rw [A6.mem_sortIvs]
    exact (List.nodup_cons.1 h).1

theorem lexLT_of_lexLE_ne {x y : Iv} (h : x.lexLE y = true) (hne : x ≠ y) : x.lexLT y = true := by
  obtain ⟨xl, xh, xp⟩ := x
  obtain ⟨yl, yh, yp⟩ := y
  simp only [Iv.lexLE, Iv.lexLT, decide_eq_true_eq] at *
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · subst h1
    refine Or.inr ⟨rfl, lt_of_le_of_ne h2 fun h3 => hne (by subst h3; rfl)⟩

/-- The eligible waiting intervals are strictly ordered when the waiting intervals are disjoint. -/
theorem eligible_lexLT (c : StepCfg) (R : Reg)
    (hd : R.waiting.Pairwise (fun w w' => ¬ w.iv.Meets w'.iv)) :
    ((R.eligible c).map Wait.iv).Pairwise (fun I J => I.lexLT J = true) := by
  have h1 : ((R.eligible c).map Wait.iv).Pairwise (fun I J => I.lexLE J = true) := by
    rw [List.pairwise_map]; exact A6.eligible_sorted c R
  have h2 : ((R.eligible c).map Wait.iv).Nodup := by
    rw [A6.eligible_iv]
    apply sortIvs_nodup
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp ?_ ((hd.filter _))
    intro w w' hw he
    exact hw (he ▸ A4d.meets_refl w.iv)
  exact (h1.and h2).imp fun h => lexLT_of_lexLE_ne h.1 h.2

/-- **T1-3. The births of one step satisfy the clauses** against the register before the step:
(A0)–(A3), (A5) per birth (`RecOK` with the oracle's guard at clock `k` and a mask oracle `hard`
that every passed gate implies), (A4) between the births, and their order. -/
theorem step_recOK (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle) (guard : ℕ → Iv → Iv)
    (hard : ℕ → Iv → Bool) (hWF : WFReg par k R) (hO : o.Admissible (par.cfg k) R)
    (hguard : guard k = o.guard) (hgate : ∀ C B, o.gate C B = true → hard k (o.guard B) = true) :
    (∀ r ∈ atClock k (birthsOf (strongRegLog (par.cfg k) o R).2),
      RecOK (FPar.ofReg par) guard hard (Reg.cc R) r) ∧
    SameClockSep (FPar.ofReg par) (atClock k (birthsOf (strongRegLog (par.cfg k) o R).2)) ∧
    (atClock k (birthsOf (strongRegLog (par.cfg k) o R).2)).Ordered := by
  obtain ⟨Rl, cs, hWl, -, hOl, hI, hround, hbirths, -, hcand, hpw⟩ :=
    RS.rsB_wf par k o R hWF hO
  obtain ⟨hcl, hco, -, -⟩ := hI
  have hcl' : Rl.cells = R.cells := hcl
  have hco' : Rl.cores = R.cores := hco
  have hbo : birthsOf (strongRegLog (par.cfg k) o R).2 =
      cs.map (fun q => (q.1, q.2, o.guard q.2)) := hbirths
  rw [hbo]
  obtain ⟨-, hgates, hevs⟩ := A6_commit (par.cfg k) o Rl _ _ hround
  have hcsEq : cs = (Rl.eligible (par.cfg k)).map
      (fun U => (U.iv, candIv (par.cfg k) Rl U.iv)) := by
    have hinj : Function.Injective
        (fun q : Iv × Iv => Event.birth q.1 q.2 (o.guard q.2)) := by
      intro q q' h
      simp only [Event.birth.injEq] at h
      exact Prod.ext h.1 h.2.1
    refine List.map_injective_iff.2 hinj ?_
    rw [hevs]
    simp [List.map_map, Function.comp_def]
  have hgate' : ∀ q ∈ cs, hard k (o.guard q.2) = true := by
    intro q hq
    rw [hcsEq] at hq
    obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hq
    exact hgate _ _ (hgates U hU)
  obtain ⟨hg1, -, -, -, -⟩ := A4d.commit_guards par k Rl hWl o hOl cs hcand hpw
  have hlt : cs.Pairwise (fun q q' => q.1.lexLT q'.1 = true) := by
    have h := eligible_lexLT (par.cfg k) Rl hWl.wait_disjoint
    have e : cs.map Prod.fst = (Rl.eligible (par.cfg k)).map Wait.iv := by
      rw [hcsEq, List.map_map]; rfl
    rw [← e, List.pairwise_map] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
    have hcl2 := A5c.cand_loop (par.cfg k) Rl hWl.cells_disjoint q.1
    have hc := (hcand q hq).1
    have hcc := hc
    unfold Reg.cand at hcc
    dsimp only at hcc
    have hclos := closureLoop_closLoop _ _ _ _ _ _ _ _ _ hcc
    rw [hco', hcl'] at hclos
    refine
      { CB := (hcl2.1 q.2 hc).1
        BS := (hg1 q hq).1
        noCut := ?_
        clos := hclos
        span := ?_
        guard := (congrFun hguard q.2).symm
        cells := hO.guard_cells q.2
        contains := hO.guard_contains q.2
        hard := hgate' q hq
        glen := Nat.le_floor (hg1 q hq).2 }
    · intro P hP hm
      obtain ⟨w, hw, hiv⟩ := (hcand q hq).2
      have := hWl.k4 w hw P (by rw [hco']; exact hP)
      rw [hiv] at this
      exact this hm
    · have := (hcl2.1 q.2 hc).2
      rw [hcl'] at this
      exact this
  · unfold SameClockSep atClock
    rw [List.map_map, List.pairwise_map]
    refine hpw.imp ?_
    intro q q' h _
    exact Nat.lt_of_not_le h
  · unfold Hist.Ordered atClock
    rw [List.map_map, List.pairwise_map]
    exact hlt.imp fun h => Or.inr ⟨rfl, h⟩

theorem mem_histOf (logs : ℕ → List Event) (n : ℕ) :
    ∀ r ∈ histOf logs n, r.k < n ∧ r ∈ atClock r.k (birthsOf (logs r.k)) := by
  induction n with
  | zero => intro r hr; simp [histOf] at hr
  | succ n ih =>
    intro r hr
    simp only [histOf, List.mem_append] at hr
    rcases hr with hr | hr
    · obtain ⟨h1, h2⟩ := ih r hr
      exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
      exact ⟨Nat.lt_succ_self n, hr⟩

theorem before_histOf (logs : ℕ → List Event) (k : ℕ) :
    ∀ n, k ≤ n → (histOf logs n).before k = histOf logs k := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    exact List.filter_eq_self.2 fun r hr => by simpa using histOf_lt _ k r hr
  | succ n hkn ih =>
    show (histOf logs n ++ atClock n (birthsOf (logs n))).before k = _
    unfold Hist.before at ih ⊢
    rw [List.filter_append, ih]
    have : (atClock n (birthsOf (logs n))).filter (fun r => decide (r.k < k)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r hr
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hr
      simpa using hkn
    rw [this, List.append_nil]

theorem fRegFrom_histOf (logs : ℕ → List Event) (a : ℕ → ℕ) (x0 : CC) {k n : ℕ} (h : k ≤ n) :
    fRegFrom a x0 (histOf logs n) k = fRegFrom a x0 (histOf logs k) k := by
  unfold fRegFrom
  rw [before_histOf logs k n h, before_histOf logs k k le_rfl]

/-- **T1-4. Proposition Ad, tier 1**: the history of a run of `WFReg` registers with admissible
oracles is admissible relative to the run's oracles (guard `(o j).guard`, mask `hard j`). -/
theorem run_adm (par : RegParams) (o : ℕ → Oracle) (R : ℕ → Reg) (hard : ℕ → Iv → Bool)
    (hR : ∀ j, R (j + 1) = (strongRegLog (par.cfg j) (o j) (R j)).1)
    (hWF : ∀ j, WFReg par j (R j)) (hO : ∀ j, (o j).Admissible (par.cfg j) (R j))
    (hgate : ∀ j C B, (o j).gate C B = true → hard j ((o j).guard B) = true) (n : ℕ) :
    Adm (FPar.ofReg par) (fun j => (o j).guard) hard (Reg.cc (R 0))
      (histOf (fun j => (strongRegLog (par.cfg j) (o j) (R j)).2) n) := by
  set logs : ℕ → List Event := fun j => (strongRegLog (par.cfg j) (o j) (R j)).2 with hlogs
  have hstep : ∀ j, _ :=
    fun j => step_recOK par j (R j) (o j) (fun j => (o j).guard) hard (hWF j) (hO j) rfl
      (hgate j)
  have hOrd : ∀ n, (histOf logs n).Ordered := by
    intro n
    induction n with
    | zero => exact List.Pairwise.nil
    | succ n ih =>
      unfold Hist.Ordered at ih ⊢
      show (histOf logs n ++ atClock n (birthsOf (logs n))).Pairwise _
      rw [List.pairwise_append]
      refine ⟨ih, (hstep n).2.2, ?_⟩
      intro r hr r' hr'
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hr'
      exact Or.inl (histOf_lt logs n r hr)
  have hSep : ∀ n, SameClockSep (FPar.ofReg par) (histOf logs n) := by
    intro n
    induction n with
    | zero => exact List.Pairwise.nil
    | succ n ih =>
      unfold SameClockSep at ih ⊢
      show (histOf logs n ++ atClock n (birthsOf (logs n))).Pairwise _
      rw [List.pairwise_append]
      refine ⟨ih, (hstep n).2.1, ?_⟩
      intro r hr r' hr' hk
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hr'
      exact absurd hk (Nat.ne_of_lt (histOf_lt logs n r hr))
  refine ⟨hOrd n, ?_, hSep n⟩
  intro r hr
  obtain ⟨hk, hmem⟩ := mem_histOf logs n r hr
  rw [fRegFrom_histOf logs _ _ hk.le]
  have e : fRegFrom (FPar.ofReg par).a (Reg.cc (R 0)) (histOf logs r.k) r.k = Reg.cc (R r.k) :=
    (run_cc par.cfg o R hR r.k).symm
  rw [e]
  exact (hstep r.k).1 r hmem

/-- **T1-5a. (K1)–(K5) from `Adm`** for the formal register at every clock, from the empty start;
`a` monotone and `⌊A t^p⌋ ≥ 2⌊G t⌋` at the tags (guards of one clock are then disjoint). -/
theorem adm_fk (F : FPar) (guard : ℕ → Iv → Iv) (hard : ℕ → Iv → Bool) (H : Hist)
    (hA : Adm F guard hard CC.empty H) (hmono : Monotone F.a)
    (hsep : ∀ k, 2 * F.gl (F.a k) ≤ F.sep (F.a k)) (t : ℕ) :
    FK F t (fReg F.a H t) := by
  have hfar : ∀ r ∈ H, ∀ P ∈ (fRegFrom F.a CC.empty H r.k).cores,
      P.iv.Sub r.B ∨ F.sep P.tag < r.B.gap P.iv :=
    fun r hr P hP => closLoop_far _ _ _ _ _ (hA.recs r hr).clos P hP
  have hI := adm_inv_before F hmono hsep guard hard H hA hfar t
  refine
    { k1 := hI.k1
      k2 := ⟨fun P hP => ?_, hI.k2g⟩
      k3 := hI.k3
      k5 := ?_
      cells_disjoint := hI.cd }
  · obtain ⟨c, hc, hsub⟩ := hI.k2c P hP
    exact ⟨c, hc, subT (hI.k3 P hP).1 hsub⟩
  · intro P hP
    obtain ⟨r, hr, e⟩ := hI.tag P hP
    exact ⟨r.k, (by simpa [Hist.before] using hr : r ∈ H ∧ r.k < t).2, e⟩

/-- **T1-5b. The closure ended**: every core current at a record's clock lies in its `B` or is at
`gap > ⌊A t_P^p⌋` from it. In particular no `B` cuts a core ((K4) of the paper). -/
theorem adm_far (F : FPar) (guard : ℕ → Iv → Iv) (hard : ℕ → Iv → Bool) (x0 : CC) (H : Hist)
    (hA : Adm F guard hard x0 H) :
    ∀ r ∈ H, ∀ P ∈ (fRegFrom F.a x0 H r.k).cores, P.iv.Sub r.B ∨ F.sep P.tag < r.B.gap P.iv := by
  intro r hr P hP
  have h := (hA.recs r hr).clos
  exact closLoop_far _ _ _ _ _ h P hP

/-- **T1-6. `Loc ⊆ LAdm`** (Definition 7.2): the local history in `Q` of an admissible history
is locally admissible in `Q`. -/
theorem restrict_mem_LAdm (F : FPar) (guard : ℕ → Iv → Iv) (hard : ℕ → Iv → Bool) (H : Hist)
    (hA : Adm F guard hard CC.empty H) (hmono : Monotone F.a)
    (hsep : ∀ k, 2 * F.gl (F.a k) ≤ F.sep (F.a k)) (Q : Iv) :
    LAdm F hard Q (H.restrict Q) := by
  have hfar : ∀ r ∈ H, ∀ P ∈ (fRegFrom F.a CC.empty H r.k).cores,
      P.iv.Sub r.B ∨ F.sep P.tag < r.B.gap P.iv :=
    fun r hr P hP => closLoop_far _ _ _ _ _ (hA.recs r hr).clos P hP
  have hR : ∀ t, RInv F Q (H.before t) := fun t =>
    rinv_all F hmono hsep guard hard H hA hfar Q _ _ (before_prefix hA.ordered t)
  have hbef : ∀ t, (H.restrict Q).before t = (H.before t).restrict Q := by
    intro t
    unfold Hist.restrict Hist.before
    rw [List.filter_filter, List.filter_filter]
    congr 1
    funext r
    exact Bool.and_comm _ _
  have hsub : ∀ t, (∀ c ∈ (fReg F.a (H.restrict Q) t).cells, c ∈ (fReg F.a H t).cells) ∧
      (∀ P ∈ (fReg F.a (H.restrict Q) t).cores, P ∈ (fReg F.a H t).cores) := by
    intro t
    have h := hR t
    show (∀ c ∈ (applyRecs F.a CC.empty ((H.restrict Q).before t)).cells,
        c ∈ (applyRecs F.a CC.empty (H.before t)).cells) ∧
      (∀ P ∈ (applyRecs F.a CC.empty ((H.restrict Q).before t)).cores,
        P ∈ (applyRecs F.a CC.empty (H.before t)).cores)
    rw [hbef]
    exact ⟨h.cells, h.cores⟩
  have hmemH : ∀ r ∈ H.restrict Q, r ∈ H ∧ r.S.Meets Q := by
    intro r hr
    simpa [Hist.restrict] using hr
  refine
    { ordered := ?_, meets := ?_, CB := ?_, BS := ?_, cells := ?_, contains := ?_, glen := ?_,
      far := ?_, hard := ?_, sep := ?_, k1 := ?_ }
  · exact List.Pairwise.sublist List.filter_sublist hA.ordered
  · exact fun r hr => (hmemH r hr).2
  · exact fun r hr => (hA.recs r (hmemH r hr).1).CB
  · exact fun r hr => (hA.recs r (hmemH r hr).1).BS
  · intro r hr c hc hm
    exact (hA.recs r (hmemH r hr).1).cells c ((hsub r.k).1 c hc) hm
  · intro r hr
    exact subT (snap_mono (hsub r.k).1 r.B) (hA.recs r (hmemH r hr).1).contains
  · exact fun r hr => (hA.recs r (hmemH r hr).1).glen
  · intro r hr P hP
    exact hfar r (hmemH r hr).1 P ((hsub r.k).2 P hP)
  · exact fun r hr => (hA.recs r (hmemH r hr).1).hard
  · exact List.Pairwise.sublist List.filter_sublist hA.sep
  · intro t
    have hFK := adm_fk F guard hard H hA hmono hsep t
    have hnd : (fReg F.a (H.restrict Q) t).cores.Nodup := nodup_cores F.a _
    let _ : Std.Symm (fun P Q : Core => F.sep (min P.tag Q.tag) < P.iv.gap Q.iv) :=
      ⟨fun P Q h => by rw [min_comm, gap_comm']; exact h⟩
    have hall := hFK.k1.forall
    exact List.Pairwise.imp_of_mem
      (fun {P Q} hP hQ hne => hall ((hsub t).2 P hP) ((hsub t).2 Q hQ) hne) hnd

end PX.FH
