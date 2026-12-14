import imbrie.I1YRoster

/-! # I1YInst · roster computation at one hard site (stage Y-1)

Round `i1c`, worker Z2. Log `I1Y_log.md` §1.

* **`reg_hardY`**: the paper's roster at one hard site after three stages (the first two regular
  records are the depth-3 words of the letter, grade `4`, site `0`, weights `1` and `0`). -/

set_option autoImplicit false

noncomputable section

namespace I1YInst

open I1YRoster

/-- The paper's roster at one hard site after three stages (`decide +kernel`, a computation of the
roster): the first two regular records are the depth-3 words of the letter, grade `4`, site `0`:
the principal one has weight `1`, the one on the diagonal part of the letter weight `0` (dropped). -/
theorem reg_hardY : ((yRun 3 (fun _ => true) 0 1 3).regular.take 2).map
    (fun x => (x.deg, x.visit.lo, x.wt)) = [(4, 0, 1), (4, 0, 0)] := by
  decide +kernel

end I1YInst
