import imbrie.PXStrong

/-! # PX · the rule-neutral run

`PX.Run` (in `PXStrong`) has the forced-birth clause `clears` as a field. `NRun` is the same
structure without it: Definition 2.4, then at every clock a weak pass followed by a strong step
satisfying (S1)–(S4), (S6), (S8). No birth rule is in the type; a rule is a predicate on an `NRun`.

* `NRun.Forced`: every pending record is assigned at every step (`Run.toNRun`, `Run.toNRun_forced`).
* `NRun.Forced.noPending`: a forced run has an empty pending stock at every clock.

A gated rule (a predicate saying which pending records must be assigned at a step) and a deadline
rule ("assigned within `m` clocks") are not defined here: they need the gate on this state and the
identification of a pending record across steps. -/

noncomputable section

namespace PX

open MBL ImbrieModel

/-- **A rule-neutral run**: the initial state, then at every clock the weak pass followed by a
strong step satisfying the interface. Nothing is said about which pending records are assigned. -/
structure NRun (P : Params) (ω : Disorder) (o : ℤ) (L : ℕ) where
  plus : Config L
  st : ℕ → State L
  step : ∀ k, StrongData (Weak.out P (st k))
  init : st 0 = init P ω o L plus
  next : ∀ k, st (k + 1) = (step k).out
  strong : ∀ k, IsStrong (step k)

namespace NRun
variable {P : Params} {ω : Disorder} {o : ℤ} {L : ℕ}

/-- The forced-birth rule: every pending record is assigned at every step. -/
def Forced (R : NRun P ω o L) : Prop := ∀ k, (R.step k).Clears

end NRun

namespace Run
variable {P : Params} {ω : Disorder} {o : ℤ} {L : ℕ}

/-- Forget the forced-birth clause. -/
def toNRun (R : Run P ω o L) : NRun P ω o L where
  plus := R.plus
  st := R.st
  step := R.step
  init := R.init
  next := R.next
  strong := R.strong

theorem toNRun_forced (R : Run P ω o L) : R.toNRun.Forced := R.clears

end Run

namespace NRun
variable {P : Params} {ω : Disorder} {o : ℤ} {L : ℕ}

/-- The output of a clearing strong step has no pending record. -/
theorem _root_.PX.StrongData.out_noPending {I : Inter L} (s : StrongData I) (hc : s.Clears) :
    s.out.NoPending := by
  refine ⟨fun q => ?_⟩
  have h := hc q.1
  have hq : s.asgQ q.1 = none := q.2
  rw [hq] at h
  exact absurd h (by simp)

/-- A forced run has an empty pending stock at every clock. -/
theorem Forced.noPending {R : NRun P ω o L} (h : R.Forced) (k : ℕ) : (R.st k).NoPending := by
  cases k with
  | zero => rw [R.init]; exact init_noPending P ω o L R.plus
  | succ k => rw [R.next]; exact (R.step k).out_noPending (h k)

end NRun

end PX
