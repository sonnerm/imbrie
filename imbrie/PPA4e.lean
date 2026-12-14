import imbrie.PPA4c
import imbrie.PPA4d
import imbrie.PPA1Total

/-!
# PPA4e: Theorem K

The statement `A4_theoremK` of `PPA4.lean`, proved from the run induction `A1Total.strong_trace`.
-/

namespace PP.A4e

open PP

/-- The event of a `next` round is not a birth. -/
theorem next_not_birth (c : StepCfg) (o : Oracle) (R R' : Reg) (ev : Event)
    (h : R.round c o = .next R' ev) : ∀ C B S, ev ≠ Event.birth C B S := by
  intro C B S hb
  subst hb
  rcases A6.round_next_cases c o R R' _ h with hs | ⟨_, _, _, _, _, _, hev⟩ |
    ⟨_, _, _, _, _, _, hev⟩
  · obtain ⟨_, _, h3⟩ := A6.scanC_stop c R _ [] R' _ hs
    simp [Event.isStop] at h3
  · cases hev
  · cases hev

/-- The last round of a trace, with the cells invariant and the middle events free of births. -/
theorem final_mid (par : RegParams) (k : ℕ) (o : Oracle) (C : List Iv)
    {R : Reg} {pre : List Event} {R' : Reg} {log : List Event}
    (T : A1Total.Trace par k o R pre R' log) (hI : R.cells = C) :
    ∃ (mid : List Event) (Rin : Reg) (evsc : List Event) (Rl : Reg) (evs2 : List Event),
      log = pre ++ mid ++ evsc ++ evs2 ∧ (∀ e ∈ mid, ∀ C B S, e ≠ Event.birth C B S) ∧
      Rin.cells = C ∧ A1Total.CoTrace par k Rin evsc Rl ∧
      WFReg par k Rl ∧ Rl.Stable (par.cfg k) ∧ Rl.round (par.cfg k) o = .done R' evs2 := by
  induction T with
  | done R pre evsc R1 R2 evs2 t hW hS hr =>
    exact ⟨[], R, evsc, R1, evs2, by simp, by simp, hI, t, hW, hS, hr⟩
  | next R pre evsc R1 R3 ev R' log t hW hS hr rest ih =>
    have h3 : R3.cells = C := by
      rw [(A6_stop_only_merge _ o R1 R3 ev hr).2.1, t.cells_eq]; exact hI
    obtain ⟨mid, Rin, evsc', Rl, evs2, hlog, hnb, h1, h2, h4, h5, h6⟩ := ih h3
    refine ⟨evsc ++ [ev] ++ mid, Rin, evsc', Rl, evs2, by rw [hlog]; simp, ?_, h1, h2, h4, h5,
      h6⟩
    intro e he C B S
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with (he | he) | he
    · obtain ⟨x, y, rfl⟩ := t.stable_events e he
      simp
    · subst he; exact next_not_birth _ o R1 R3 _ hr C B S
    · exact hnb e he C B S

theorem theoremK (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle)
    (hWF : WFReg par k R) (hO : o.Admissible (par.cfg k) R) :
    WFReg par (k + 1) (strongReg (par.cfg k) o R) := by
  obtain ⟨R', log, _, hR, _, T⟩ := A1Total.strong_trace par k R o hWF hO
  obtain ⟨mid, Rin, evsc, Rl, evs2, _, _, h1, h2, hW, hS, hr⟩ :=
    final_mid par k o R.cells T (by rfl)
  have hc : Rl.cells = R.cells := by rw [h2.cells_eq, h1]
  have hO' := A1Total.adm_of_cells (par.cfg k) R Rl o hO hc
  rw [hR]
  exact
    { k1 := A4c.done_k1 par k Rl o hW hS hO' R' evs2 hr
      k2 := A4d.done_k2 par k Rl o hW hS hO' R' evs2 hr
      k3 := A4d.done_k3 par k Rl o hW hS hO' R' evs2 hr
      k4 := A4c.done_k4 par k Rl o hW hS hO' R' evs2 hr
      k5 := A4c.done_k5 par k Rl o hW hS hO' R' evs2 hr
      tag_sched := A4c.done_tag_sched par k Rl o hW hS hO' R' evs2 hr
      w := A4c.done_w par k Rl o hW hS hO' R' evs2 hr
      wait_disjoint := A4c.done_wait_disjoint par k Rl o hW hS hO' R' evs2 hr
      cells_disjoint := A4d.done_cells_disjoint par k Rl o hW hS hO' R' evs2 hr
      o := A4c.done_o par k Rl o hW hS hO' R' evs2 hr }

end PP.A4e
