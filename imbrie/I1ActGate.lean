import imbrie.RPStep
import imbrie.PPA6

/-! # I1ActGate · every birth committed by the register step passed the gate

The register part (`strongRegLog_gate`): a `.birth C B S` event in the log of `PP.strongRegLog c o R`
is produced only by the committing round, where every candidate passed `o.gate` (`PP.A6_commit`,
`PP.A6.round_done_cases`); the events of G2 (`coalesce`) and of a round that does not commit
(`PP.A6.round_next_cases`) are stops and raises. `birth_gate` lifts this to `PX.RP.bsG`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1ActGate

open PX PX.PW PX.RS PX.RP

/-! ## The register step: a birth of the log passed the gate -/

section Reg

/-- G2 logs no birth. -/
theorem coalesce_noBirth (c : PP.StepCfg) :
    ∀ (f : ℕ) (R R1 : PP.Reg) (evs : List PP.Event), PP.Reg.coalesce c f R = some (R1, evs) →
      ∀ e ∈ evs, e.isBirth = false := by
  intro f
  induction f with
  | zero =>
    intro R R1 evs h e he
    cases hfp : PP.Reg.findPair c R with
    | none =>
      simp only [PP.Reg.coalesce, hfp, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2] at he
      simp at he
    | some xy => simp [PP.Reg.coalesce, hfp] at h
  | succ f ih =>
    intro R R1 evs h e he
    cases hfp : PP.Reg.findPair c R with
    | none =>
      simp only [PP.Reg.coalesce, hfp, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2] at he
      simp at he
    | some xy =>
      obtain ⟨x, y⟩ := xy
      cases hc : PP.Reg.coalesce c f (PP.Reg.merge R (x.iv.hull y.iv)) with
      | none => simp [PP.Reg.coalesce, hfp, hc] at h
      | some r =>
        obtain ⟨R2, evs2⟩ := r
        simp only [PP.Reg.coalesce, hfp, hc, Option.map, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2] at he
        rcases List.mem_cons.1 he with he | he
        · rw [he]; rfl
        · exact ih _ _ _ hc e he

/-- A stop of phase C is not a birth. -/
theorem scanC_noBirth (c : PP.StepCfg) (R : PP.Reg) :
    ∀ (Us : List PP.Wait) (acc : List (PP.Iv × PP.Iv)) (R' : PP.Reg) (ev : PP.Event),
      PP.Reg.scanC c R Us acc = .stop R' ev → ev.isBirth = false := by
  intro Us
  induction Us with
  | nil => intro acc R' ev h; simp [PP.Reg.scanC] at h
  | cons U Us ih =>
    intro acc R' ev h
    cases hc : PP.Reg.cand c R U.iv with
    | ok B =>
      simp only [PP.Reg.scanC, hc] at h
      exact ih _ _ _ h
    | stopA U' =>
      simp only [PP.Reg.scanC, hc, PP.Reg.ScanOut.stop.injEq] at h
      rw [← h.2]; rfl
    | stopB Pc =>
      simp only [PP.Reg.scanC, hc, PP.Reg.ScanOut.stop.injEq] at h
      rw [← h.2]; rfl
    | stopC1 U' =>
      simp only [PP.Reg.scanC, hc, PP.Reg.ScanOut.stop.injEq] at h
      rw [← h.2]; rfl
    | stuck => simp [PP.Reg.scanC, hc] at h

/-- A round that does not commit logs no birth. -/
theorem round_next_noBirth (c : PP.StepCfg) (o : PP.Oracle) (R R' : PP.Reg) (ev : PP.Event)
    (h : PP.Reg.round c o R = .next R' ev) : ev.isBirth = false := by
  rcases PP.A6.round_next_cases c o R R' ev h with hs | ⟨_, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, rfl⟩
  · exact scanC_noBirth c R _ _ _ _ hs
  · rfl
  · rfl

/-- The births of a committing round passed the gate. -/
theorem round_done_gate (c : PP.StepCfg) (o : PP.Oracle) (R R' : PP.Reg) (evs : List PP.Event)
    (h : PP.Reg.round c o R = .done R' evs) (C B S : PP.Iv) (hb : PP.Event.birth C B S ∈ evs) :
    o.gate C B = true := by
  rcases PP.A6.round_done_cases c o R R' evs h with ⟨-, -, rfl⟩ | ⟨cs, -, -, hf, -, rfl⟩
  · simp at hb
  · obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hb
    simp only [PP.Event.birth.injEq] at hqe
    obtain ⟨rfl, rfl, -⟩ := hqe
    rw [List.find?_eq_none] at hf
    simpa using hf q hq

/-- The loop G2 → G3–G6: every birth of the log passed the gate (if those of the initial log did). -/
theorem runFuel_gate (c : PP.StepCfg) (o : PP.Oracle) :
    ∀ (f : ℕ) (R : PP.Reg) (log0 : List PP.Event) (R' : PP.Reg) (log : List PP.Event),
      PP.runFuel c o f R log0 = .done R' log →
      (∀ C B S, PP.Event.birth C B S ∈ log0 → o.gate C B = true) →
      ∀ C B S, PP.Event.birth C B S ∈ log → o.gate C B = true := by
  intro f
  induction f with
  | zero => intro R log0 R' log h; simp [PP.runFuel] at h
  | succ f ih =>
    intro R log0 R' log h h0
    cases hco : PP.Reg.coalesce c R.opCount R with
    | none => simp [PP.runFuel, hco] at h
    | some r =>
      obtain ⟨R1, evs⟩ := r
      have hev := coalesce_noBirth c _ _ _ _ hco
      cases hr : PP.Reg.round c o R1 with
      | stuck => simp [PP.runFuel, hco, hr] at h
      | done R2 evs2 =>
        simp only [PP.runFuel, hco, hr, PP.Result.done.injEq] at h
        obtain ⟨-, rfl⟩ := h
        intro C B S hb
        rcases List.mem_append.1 hb with hb | hb
        · rcases List.mem_append.1 hb with hb | hb
          · exact h0 C B S hb
          · exact absurd (hev _ hb) (by simp [PP.Event.isBirth])
        · exact round_done_gate c o R1 R2 evs2 hr C B S hb
      | next R2 ev =>
        simp only [PP.runFuel, hco, hr] at h
        refine ih R2 _ R' log h ?_
        intro C B S hb
        rcases List.mem_append.1 hb with hb | hb
        · rcases List.mem_append.1 hb with hb | hb
          · exact h0 C B S hb
          · exact absurd (hev _ hb) (by simp [PP.Event.isBirth])
        · rw [List.mem_singleton] at hb
          have hn := round_next_noBirth c o R1 R2 ev hr
          rw [← hb] at hn
          simp [PP.Event.isBirth] at hn

/-- **Every birth of the register step passed the gate.** -/
theorem strongRegLog_gate (c : PP.StepCfg) (o : PP.Oracle) (R : PP.Reg) (C B S : PP.Iv)
    (hb : PP.Event.birth C B S ∈ (PP.strongRegLog c o R).2) : o.gate C B = true := by
  unfold PP.strongRegLog at hb
  cases hres : PP.strongRegResult c o R with
  | done R' log =>
    rw [hres] at hb
    unfold PP.strongRegResult at hres
    exact runFuel_gate c o _ _ [] R' log hres (by simp) C B S hb
  | outOfFuel => rw [hres] at hb; simp at hb
  | stuck => rw [hres] at hb; simp at hb

/-- A triple of `RS.births log` is a birth event of `log`. -/
theorem mem_births {log : List PP.Event} {e : PP.Iv × PP.Iv × PP.Iv} (h : e ∈ births log) :
    PP.Event.birth e.1 e.2.1 e.2.2 ∈ log := by
  unfold births at h
  obtain ⟨ev, hev, hm⟩ := List.mem_filterMap.1 h
  cases ev with
  | birth C B S =>
    simp only [Option.some.injEq] at hm
    subst hm
    exact hev
  | stable x y => simp at hm
  | stopA x y => simp at hm
  | stopB x y => simp at hm
  | stopC1 x y => simp at hm
  | stopC2 x y => simp at hm
  | raise C => simp at hm

end Reg

/-! ## The rule's step and the rule's run -/

section Step
variable {L : ℕ}

/-- **Every birth committed by the rule's step passed the gate** (any pass, state, register and
gate): `gate (pass Y) R C B = true` for every birth `τ` of the step. -/
theorem birth_gate (P : Params) (par : PP.RegParams) (gate : GateRule L) (pass : Pass L)
    (Y : GState L) (R : PP.Reg) (τ : TIdxG P par gate pass Y R) :
    gate (pass Y) R (bCG τ) (bBG τ) = true := by
  have hmem : (bsG P par gate pass Y R).get τ.1 ∈ bsG P par gate pass Y R := List.get_mem _ _
  exact strongRegLog_gate (cfg par Y.st.k) (oracleG P gate pass Y R) R _ _ _ (mem_births hmem)

end Step

end I1ActGate
