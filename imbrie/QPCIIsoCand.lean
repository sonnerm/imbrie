import imbrie.PPDefs

/-! # QPCIIsoCand (package ISO, step 1): the candidate does not depend on the waiting list

Round QA (2026-12-07), package **ISO**. Log: `QP_ISO_log.md`.

`PP.Reg.closureLoop` reads the register only through `cells`, `cores` and the `find?` stop checks
on the list `others`. If two runs with the same cells and cores both return `.ok`, no stop fired
in either, so the two trajectories coincide.

* `closureLoop_ok_unique`: two `.ok` outcomes of the closure loop with equal cells and cores and
  the same start are equal (the `others` lists and the `ll`/`lr` markers may differ).
* `cand_ok_unique`: `R.cand c C = .ok B` and `R'.cand c C = .ok B'` with equal cells and cores
  give `B = B'`. -/

set_option autoImplicit false

namespace QPCI.Iso

/-- **The closure loop's `.ok` outcome depends only on cells and cores.** -/
theorem closureLoop_ok_unique (c : PP.StepCfg) {R R' : PP.Reg} (hc : R.cells = R'.cells)
    (hk : R.cores = R'.cores) (o o' : List PP.Iv) (B0 : PP.Iv) (f : ℕ) :
    ∀ (B : PP.Iv) (ll lr ll' lr' : Option PP.Core) (B1 B2 : PP.Iv),
      PP.Reg.closureLoop c R o B0 f B ll lr = .ok B1 →
      PP.Reg.closureLoop c R' o' B0 f B ll' lr' = .ok B2 → B1 = B2 := by
  induction f with
  | zero =>
    intro B ll lr ll' lr' B1 B2 h1 h2
    unfold PP.Reg.closureLoop at h1 h2
    rw [← hc, ← hk] at h2
    split at h1
    · cases h1
    split at h2
    · cases h2
    split_ifs at h1 h2
    · dsimp only at h1; split at h1 <;> cases h1
    split at h1
    · cases h1
    rename_i hfc
    split at h2
    · rename_i hfc'; rw [hfc] at hfc'; cases hfc'
    split at h1
    · cases h1
    split at h2
    · cases h2
    cases h1; cases h2; rfl
  | succ f ih =>
    intro B ll lr ll' lr' B1 B2 h1 h2
    unfold PP.Reg.closureLoop at h1 h2
    rw [← hc, ← hk] at h2
    split at h1
    · cases h1
    split at h2
    · cases h2
    split_ifs at h1 h2
    · dsimp only at h1; split at h1 <;> cases h1
    split at h1
    · rename_i P hP
      split at h2
      · rename_i P' hP'
        rw [hP] at hP'
        cases hP'
        exact ih _ _ _ _ _ B1 B2 h1 h2
      · rename_i hP'; rw [hP] at hP'; cases hP'
    · rename_i hfc
      split at h2
      · rename_i P' hP'; rw [hfc] at hP'; cases hP'
      split at h1
      · cases h1
      split at h2
      · cases h2
      cases h1; cases h2; rfl

/-- **The candidate depends only on cells and cores** (when both are `.ok`). -/
theorem cand_ok_unique (c : PP.StepCfg) {R R' : PP.Reg} (hc : R.cells = R'.cells)
    (hk : R.cores = R'.cores) (C B B' : PP.Iv) (h : R.cand c C = .ok B)
    (h' : R'.cand c C = .ok B') : B = B' := by
  unfold PP.Reg.cand at h h'
  dsimp only at h h'
  rw [← hc, ← hk] at h'
  exact closureLoop_ok_unique c hc hk _ _ _ _ _ _ _ _ _ _ _ h h'

end QPCI.Iso
