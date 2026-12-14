import imbrie.I1OpStep
import imbrie.RPZero
import imbrie.I1Hist

/-!
# I1OpRun: the formal run for an arbitrary history; agreement (tier 2, the run)

Source: `imbrie/formal_run.md` §3.2 (Lemma R), §5 (the formal run with the decisions frozen by
the history), §6.1 (Theorem A, (c)–(e)), §11 tier L2 ("`Run ω = OpRun (H ω) (μ ω) ω` is a
one-line induction: this is Lemma R"); brief FR12 (`imbrie/fables_opinion.md` §293.3 item 3).
Log: `I1Op_log.md`.

* `birthsAt H j`: the births `(C, B, S)` of the records of clock `j` of a history `H`
  (F1's type `I1Hist.Hist`, clock = step number of the run).
* **`formalRun P par D pass Y0 F0 H`**: the run from the start `(Y0, F0)` in which the step of
  clock `j` is `opStep` with the births `birthsAt H j` of an **arbitrary** history `H`: the
  decisions of the register (seeds, mergers, stops, raises, gates) are not made; the commits are
  read from `H` and made unconditionally. It is total: no gate, no admissibility (the rotation of
  a birth is `D` applied to the slices of its matrix, defined for every matrix).
* `IsRuleRun … gate X n`: `X` follows the rule's step over `pass` for `n` steps (the rule's run
  `PX.RP.runStW` along which the datum is gated: `runStW_isRuleRun`). `runBs`, `runHist`: its
  births and its history.
* **`agreement`** (the tier-2 part of Theorem A): a rule run, stripped, is `formalRun` at every
  history whose births of the clocks `< n` are those of the run; `agreement_own`: at its own
  history; **`agreement_runStW`**: for `PX.RP.runStW`.
* `runHist_eq_I1Hist`: the bridge to F1 (the run's history is `I1Hist.runHist` of the run's
  oracles).

**Against the maintainer's formal run `FH*`** (rebase R1, `I1FH_rebase_log.md`; the bridges are in the
leaf file `I1FHBridge.lean`). `birthsAt H j` is upstream's `H.trips j` and `recsAt` is upstream's
`atClock`, both by `rfl` (kept literal: thirty higher files unfold them). Upstream's `opRun` is the image
of `formalRun` under `stripW` (from a start at PX clock `1`, along a history sorted by clock), and the
history `runHist` of `PX.RP.runStW` is upstream's `PX.FH.runHist`.

What the paper supplies as hypotheses: (ZN) is in the pass (`gpassZ`); the refusal branch of the
admission test is inside the pass and is run by `formalRun` as it is (no hypothesis (NR), see the
log D6). `IsGated` along the run is a theorem of the tree (`RP.runW_inv`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1OpRun

open PX.PW PX.RS PX.RP I1OpStep

/-! ## Histories -/

/-- The births `(C, B, S)` of the records of clock `j` of a history, in list order. -/
def birthsAt (H : I1Hist.Hist) (j : ℕ) : List (PP.Iv × PP.Iv × PP.Iv) :=
  (H.filter (fun β => decide (β.k = j))).map (fun β => (β.C, β.B, β.S))

/-- The records of clock `j` of a list of births. -/
def recsAt (j : ℕ) (bs : List (PP.Iv × PP.Iv × PP.Iv)) : I1Hist.Hist :=
  bs.map (fun q => ⟨j, q.1, q.2.1, q.2.2⟩)

theorem birthsAt_append (H H' : I1Hist.Hist) (j : ℕ) :
    birthsAt (H ++ H') j = birthsAt H j ++ birthsAt H' j := by
  unfold birthsAt
  rw [List.filter_append, List.map_append]

theorem birthsAt_recsAt_self (j : ℕ) (bs : List (PP.Iv × PP.Iv × PP.Iv)) :
    birthsAt (recsAt j bs) j = bs := by
  induction bs with
  | nil => rfl
  | cons q bs ih =>
    have e : birthsAt (recsAt j (q :: bs)) j = q :: birthsAt (recsAt j bs) j := by
      simp [birthsAt, recsAt]
    rw [e, ih]

theorem birthsAt_of_lt {H : I1Hist.Hist} {j : ℕ} (h : ∀ β ∈ H, β.k < j) : birthsAt H j = [] := by
  unfold birthsAt
  have e : H.filter (fun β => decide (β.k = j)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro β hβ
    have := h β hβ
    simp only [decide_eq_true_eq]
    omega
  rw [e]
  rfl

theorem birthsAt_recsAt_ne {i j : ℕ} (h : i ≠ j) (bs : List (PP.Iv × PP.Iv × PP.Iv)) :
    birthsAt (recsAt i bs) j = [] := by
  unfold birthsAt recsAt
  have e : (bs.map (fun q => (⟨i, q.1, q.2.1, q.2.2⟩ : I1Geom.BirthRec))).filter
      (fun β => decide (β.k = j)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro β hβ
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hβ
    simpa using h
  rw [e]
  rfl

theorem recsAt_clock {j : ℕ} {bs : List (PP.Iv × PP.Iv × PP.Iv)} {β : I1Geom.BirthRec}
    (h : β ∈ recsAt j bs) : β.k = j := by
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp h
  rfl

/-! ## The formal run -/

section Formal
variable {L : ℕ} (P : PX.Params) (par : PP.RegParams) (D : Diag L) (pass : Pass L)

/-- One step of the formal run: the pass, then the commits `bs` on its output. -/
def fStep (bs : List (PP.Iv × PP.Iv × PP.Iv)) (x : GState L × PP.Reg) : GState L × PP.Reg :=
  opStep P D (cfg par x.1.st.k) (pass x.1) x.2 bs

/-- **The formal run** from the start `(Y0, F0)` along an arbitrary history `H`: the operator
part of the start, then at clock `j` the pass and the commits of the births `birthsAt H j`. -/
def formalRun (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) : ℕ → GState L × PP.Reg
  | 0 => (strip Y0, cc F0)
  | j + 1 => fStep P par D pass (birthsAt H j) (formalRun Y0 F0 H j)

theorem formalRun_succ (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) (j : ℕ) :
    formalRun P par D pass Y0 F0 H (j + 1) =
      fStep P par D pass (birthsAt H j) (formalRun P par D pass Y0 F0 H j) := rfl

/-- The formal run reads the start only through its operator part. -/
theorem formalRun_congr_start {Y0 Y0' : GState L} {F0 F0' : PP.Reg} (hY : strip Y0 = strip Y0')
    (hF : cc F0 = cc F0') (H : I1Hist.Hist) :
    formalRun P par D pass Y0 F0 H = formalRun P par D pass Y0' F0' H := by
  funext j
  induction j with
  | zero =>
    show (strip Y0, cc F0) = (strip Y0', cc F0')
    rw [hY, hF]
  | succ j ih =>
    show fStep P par D pass (birthsAt H j) (formalRun P par D pass Y0 F0 H j) =
      fStep P par D pass (birthsAt H j) (formalRun P par D pass Y0' F0' H j)
    rw [ih]

/-- The clock of the formal run advances by one per step (for a pass that keeps the clock). -/
theorem formalRun_clock (hclock : ∀ Y, (pass Y).st.k = Y.st.k) (Y0 : GState L) (F0 : PP.Reg)
    (H : I1Hist.Hist) (j : ℕ) : (formalRun P par D pass Y0 F0 H j).1.st.k = Y0.st.k + j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show (pass (formalRun P par D pass Y0 F0 H j).1).st.k + 1 = Y0.st.k + (j + 1)
    rw [hclock, ih]
    omega

end Formal

/-! ## Rule runs, their births and histories -/

section Runs
variable {L : ℕ} (P : PX.Params) (par : PP.RegParams) (D : Diag L) (pass : Pass L)

/-- **A rule run over a pass**, for `n` steps: every pair is the rule's step on the previous one
(`PX.RP.ruleDataG` for the state, `PX.RP.regG` for the register). -/
def IsRuleRun (gate : GateRule L) (X : ℕ → GState L × PP.Reg) (n : ℕ) : Prop :=
  ∀ j < n, X (j + 1) = ((ruleDataG P par D gate pass (X j).1 (X j).2).out,
    regG P par gate pass (X j).1 (X j).2)

/-- The births of step `j` of a sequence of pairs. -/
def runBs (gate : GateRule L) (X : ℕ → GState L × PP.Reg) (j : ℕ) :
    List (PP.Iv × PP.Iv × PP.Iv) :=
  bsG P par gate pass (X j).1 (X j).2

/-- **The history of the first `n` steps**: the births of step `j` as records of clock `j`. -/
def runHist (gate : GateRule L) (X : ℕ → GState L × PP.Reg) : ℕ → I1Hist.Hist
  | 0 => []
  | n + 1 => runHist gate X n ++ recsAt n (runBs P par pass gate X n)

theorem runHist_clock (gate : GateRule L) (X : ℕ → GState L × PP.Reg) :
    ∀ n, ∀ β ∈ runHist P par pass gate X n, β.k < n := by
  intro n
  induction n with
  | zero => intro β h; exact absurd h List.not_mem_nil
  | succ n ih =>
    intro β h
    rcases List.mem_append.mp h with h | h
    · exact Nat.lt_succ_of_lt (ih β h)
    · rw [recsAt_clock h]; exact Nat.lt_succ_self n

/-- The births of clock `j < n` of the history of `n` steps are the births of step `j`. -/
theorem birthsAt_runHist (gate : GateRule L) (X : ℕ → GState L × PP.Reg) :
    ∀ n j, j < n → birthsAt (runHist P par pass gate X n) j = runBs P par pass gate X j := by
  intro n
  induction n with
  | zero => intro j h; omega
  | succ n ih =>
    intro j hj
    show birthsAt (runHist P par pass gate X n ++ recsAt n (runBs P par pass gate X n)) j = _
    rw [birthsAt_append]
    rcases Nat.lt_or_ge j n with h | h
    · rw [ih j h, birthsAt_recsAt_ne (by omega), List.append_nil]
    · have hjn : j = n := by omega
      subst hjn
      rw [birthsAt_of_lt (runHist_clock P par pass gate X j), birthsAt_recsAt_self,
        List.nil_append]

/-- The run's history is sorted by clock. -/
theorem runHist_sorted (gate : GateRule L) (X : ℕ → GState L × PP.Reg) :
    ∀ n, (runHist P par pass gate X n).Pairwise (fun β β' => β.k ≤ β'.k) := by
  intro n
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    show (runHist P par pass gate X n ++ recsAt n (runBs P par pass gate X n)).Pairwise _
    rw [List.pairwise_append]
    refine ⟨ih, ?_, ?_⟩
    · rw [List.pairwise_iff_forall_sublist]
      intro a b hab
      have ha := recsAt_clock (hab.subset List.mem_cons_self)
      have hb := recsAt_clock (hab.subset (List.mem_cons_of_mem _ List.mem_cons_self))
      omega
    · intro a ha b hb
      have := runHist_clock P par pass gate X n a ha
      rw [recsAt_clock hb]
      omega

/-! ## Agreement and Lemma R -/

/-- **Agreement, the tier-2 part of Theorem A.** For a pass that commutes with `strip`, a rule run
of `n` steps, stripped, is the formal run from its own start along every history `H` whose births
of the clocks `< n` are those of the run. -/
theorem agreement (hpass : ∀ Y, pass (strip Y) = strip (pass Y)) {gate : GateRule L}
    {X : ℕ → GState L × PP.Reg} {n : ℕ} (hX : IsRuleRun P par D pass gate X n)
    (H : I1Hist.Hist) (hH : ∀ j < n, birthsAt H j = runBs P par pass gate X j) :
    ∀ j ≤ n, stripPair (X j) = formalRun P par D pass (X 0).1 (X 0).2 H j := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih' := ih (by omega)
    rw [hX j (by omega), step_factor P par D gate pass hpass]
    show _ = fStep P par D pass (birthsAt H j) (formalRun P par D pass (X 0).1 (X 0).2 H j)
    rw [← ih', hH j (by omega)]
    rfl

/-- **Agreement at the run's own history.** -/
theorem agreement_own (hpass : ∀ Y, pass (strip Y) = strip (pass Y)) {gate : GateRule L}
    {X : ℕ → GState L × PP.Reg} {n : ℕ} (hX : IsRuleRun P par D pass gate X n) :
    ∀ j ≤ n, stripPair (X j) =
      formalRun P par D pass (X 0).1 (X 0).2 (runHist P par pass gate X n) j :=
  agreement P par D pass hpass hX _ (fun j hj => birthsAt_runHist P par pass gate X n j hj)

end Runs

/-! ## The rule's runs as rule runs -/

section Instances
variable {L : ℕ} (P : PX.Params) (par : PP.RegParams) (D : Diag L)

/-- **`PX.RP.runStW` is a rule run over `gpassZ`** wherever the rule's datum is gated (the
fallback of `safeDataZ` is not taken: `RP.runW_inv`). -/
theorem runStW_isRuleRun (gate : GateRule L) (Y0 : GState L) (R0 : PP.Reg) (n : ℕ)
    (hg : ∀ j < n, IsGated P (ruleDataG P par D gate (gpassZ P) (runStW P par D gate Y0 R0 j).1
      (runStW P par D gate Y0 R0 j).2)) :
    IsRuleRun P par D (gpassZ P) gate (runStW P par D gate Y0 R0) n := by
  intro j hj
  show ((safeDataZ P par D gate (runStW P par D gate Y0 R0 j).1
    (runStW P par D gate Y0 R0 j).2).out, _) = _
  rw [safeDataZ_eq P par D gate _ _ (hg j hj)]

/-- **Agreement for the rule's run `PX.RP.runStW`** (headline): if the rule's datum is gated at
the steps `< n`, the run, stripped, is the formal run from its start along its own history. -/
theorem agreement_runStW (gate : GateRule L) (Y0 : GState L) (R0 : PP.Reg) (n : ℕ)
    (hg : ∀ j < n, IsGated P (ruleDataG P par D gate (gpassZ P) (runStW P par D gate Y0 R0 j).1
      (runStW P par D gate Y0 R0 j).2)) :
    ∀ j ≤ n, stripPair (runStW P par D gate Y0 R0 j) =
      formalRun P par D (gpassZ P) Y0 R0
        (runHist P par (gpassZ P) gate (runStW P par D gate Y0 R0) n) j :=
  agreement_own P par D (gpassZ P) (strip_gpassZ P) (runStW_isRuleRun P par D gate Y0 R0 n hg)

end Instances

/-! ## Bridges to F1 (`I1Hist`, `I1Geom`) -/

section Bridge
variable {L : ℕ} (P : PX.Params) (par : PP.RegParams) (D : Diag L)

/-- The oracles of the rule's run `PX.RP.runStW` (computed from the state). -/
def runOracles (gate : GateRule L) (Y0 : GState L) (R0 : PP.Reg) (j : ℕ) : PP.Oracle :=
  oracleG P gate (gpassZ P) (runStW P par D gate Y0 R0 j).1 (runStW P par D gate Y0 R0 j).2

theorem runStW_cfg (gate : GateRule L) (Y0 : GState L) (R0 : PP.Reg) (hk : Y0.st.k = 1) (j : ℕ) :
    cfg par (runStW P par D gate Y0 R0 j).1.st.k = par.cfg j := by
  rw [runStW_clock, hk]
  exact (congrArg (cfg par) (Nat.add_comm 1 j)).trans (cfg_succ par j)

/-- The register of the rule's run from a start at PX clock `1` is F1's register run of its
oracles. -/
theorem runStW_reg (gate : GateRule L) (Y0 : GState L) (R0 : PP.Reg) (hk : Y0.st.k = 1) :
    ∀ j, (runStW P par D gate Y0 R0 j).2 =
      I1Hist.regRun par (runOracles P par D gate Y0 R0) R0 j := by
  apply I1Hist.regRun_unique par (runOracles P par D gate Y0 R0) R0
    (fun j => (runStW P par D gate Y0 R0 j).2) rfl
  intro j
  show (PP.strongRegLog (cfg par (runStW P par D gate Y0 R0 j).1.st.k)
    (runOracles P par D gate Y0 R0 j) (runStW P par D gate Y0 R0 j).2).1 = _
  rw [runStW_cfg P par D gate Y0 R0 hk j]

theorem recsAt_births (j : ℕ) (log : List PP.Event) : recsAt j (births log) = I1Hist.births j log :=
  (I1Hist.births_eq_map j log).symm

/-- **The history of the rule's run is F1's history** `I1Hist.runHist` of its oracles (from a
start at PX clock `1`: step `j` is register clock `j`). -/
theorem runHist_eq_I1Hist (gate : GateRule L) (Y0 : GState L) (R0 : PP.Reg) (hk : Y0.st.k = 1) :
    ∀ n, runHist P par (gpassZ P) gate (runStW P par D gate Y0 R0) n =
      I1Hist.runHist par (runOracles P par D gate Y0 R0) R0 n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show runHist P par (gpassZ P) gate (runStW P par D gate Y0 R0) n ++
        recsAt n (bsG P par gate (gpassZ P) (runStW P par D gate Y0 R0 n).1
          (runStW P par D gate Y0 R0 n).2) =
      I1Hist.runHist par (runOracles P par D gate Y0 R0) R0 n ++
        I1Hist.stepHist par (runOracles P par D gate Y0 R0) R0 n
    rw [ih]
    congr 1
    unfold I1Hist.stepHist
    rw [← runStW_reg P par D gate Y0 R0 hk n, ← runStW_cfg P par D gate Y0 R0 hk n,
      ← recsAt_births]
    rfl

/-- Splitting a history sorted by clock at clock `j`. -/
theorem filter_lt_succ {H : I1Hist.Hist} (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (j : ℕ) :
    H.filter (fun β => decide (β.k < j + 1)) =
      H.filter (fun β => decide (β.k < j)) ++ H.filter (fun β => decide (β.k = j)) := by
  induction H with
  | nil => rfl
  | cons β H ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs
    have ih' := ih h2
    rcases Nat.lt_trichotomy β.k j with h | h | h
    · rw [List.filter_cons_of_pos (p := fun β : I1Geom.BirthRec => decide (β.k < j + 1))
          (by simpa using (show β.k < j + 1 by omega)),
        List.filter_cons_of_pos (p := fun β : I1Geom.BirthRec => decide (β.k < j)) (by simpa using h),
        List.filter_cons_of_neg (p := fun β : I1Geom.BirthRec => decide (β.k = j))
          (by simpa using (show β.k ≠ j by omega)),
        ih', List.cons_append]
    · have e1 : H.filter (fun β => decide (β.k < j)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro β' hβ'
        have := h1 β' hβ'
        simp only [decide_eq_true_eq]
        omega
      have e2 : H.filter (fun β => decide (β.k < j + 1)) =
          H.filter (fun β => decide (β.k = j)) := by
        apply List.filter_congr
        intro β' hβ'
        have := h1 β' hβ'
        simp only [decide_eq_decide]
        omega
      rw [List.filter_cons_of_pos (p := fun β : I1Geom.BirthRec => decide (β.k < j + 1))
          (by simpa using (show β.k < j + 1 by omega)),
        List.filter_cons_of_neg (p := fun β : I1Geom.BirthRec => decide (β.k < j))
          (by simpa using (show ¬ β.k < j by omega)),
        List.filter_cons_of_pos (p := fun β : I1Geom.BirthRec => decide (β.k = j)) (by simpa using h),
        e1, e2, List.nil_append]
    · rw [List.filter_cons_of_neg (p := fun β : I1Geom.BirthRec => decide (β.k < j + 1))
          (by simpa using (show ¬ β.k < j + 1 by omega)),
        List.filter_cons_of_neg (p := fun β : I1Geom.BirthRec => decide (β.k < j))
          (by simpa using (show ¬ β.k < j by omega)),
        List.filter_cons_of_neg (p := fun β : I1Geom.BirthRec => decide (β.k = j))
          (by simpa using (show β.k ≠ j by omega)),
        ih']

theorem foldl_congr_mem {α β : Type} (f g : α → β → α) :
    ∀ (l : List β) (a : α), (∀ b ∈ l, ∀ a, f a b = g a b) → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | b :: l, a, h => by
    simp only [List.foldl_cons]
    rw [h b List.mem_cons_self a]
    exact foldl_congr_mem f g l _ (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))

/-- The commits of the births of clock `j` are F1's commits of the records of clock `j`. -/
theorem commitBs_birthsAt (H : I1Hist.Hist) (j : ℕ) (R : PP.Reg) :
    commitBs (par.cfg j) R (birthsAt H j) =
      (H.filter (fun β => decide (β.k = j))).foldl (I1Geom.commitRec par) R := by
  unfold commitBs birthsAt
  rw [List.foldl_map]
  apply foldl_congr_mem
  intro β hβ R'
  have hk : β.k = j := by simpa using (List.mem_filter.mp hβ).2
  show R'.commitOne (par.cfg j) β.C β.B β.S = R'.commitOne (par.cfg β.k) β.C β.B β.S
  rw [hk]

end Bridge

end I1OpRun
