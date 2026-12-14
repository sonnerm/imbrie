import imbrie.SHPrefix
import imbrie.SHPass

/-! # SH · the run of the rule from the prefix: a hard site in every booking, positive windows

* `hardInv_ruleRun`: `HardInv n.τ0 ω o` at every step of `RP.runStW` from `SB.start`/`SB.startReg`,
  for every `Diag`, every `GateRule`, under `P.Valid` alone (it does not need `SB.Hyp`, `Small`,
  `Compat`, `Sched`, the unit box: the invariant is combinatorial).
* `hardBooked_ruleRun`: `RT.HardBooked` along that run (the hypothesis of `RT.window_pos_of_hard`).
* The consumers, at the rule's parameters `RT.withRq bp P ω o` (the radius-scaled pass) with
  `0 < τ_0 := n.τ0`, for **every** ordinary record (selected or not) at every step:
  `rq_ge_ruleRun` (`τ_0 ≤ rq`) and `win_pos_ruleRun` (`τ_0 ε^{κ p_g} ≤ δ_g`, `0 < δ_g`,
  `Weak.fd = fδ δ_g`). -/

noncomputable section
open scoped Classical

namespace PX.SH

open MBL ImbrieModel PX.PW PX.RS PX.RP

variable {L : ℕ} {P : Params} {par : PP.RegParams} (D : Diag L) (gate : GateRule L)
  {n : Birth.Stage.Numerics} {ω : Disorder} {o : ℤ} {plus : Config L}

/-- The state after `j` steps of the rule's run from the prefix. -/
abbrev runX (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)
    (n : Birth.Stage.Numerics) (ω : Disorder) (o : ℤ) (plus : Config L) (j : ℕ) : GState L :=
  (runStW P par D gate (SB.start P n ω o L par plus) (SB.startReg P n ω o L par) j).1

/-- **`HardInv` along the rule's run from the prefix.** -/
theorem hardInv_ruleRun (hP : P.Valid) (j : ℕ) :
    HardInv n.τ0 ω o (runX P par D gate n ω o plus j) :=
  hardInv_runStW D gate hP (hardInv_start P n ω o L par plus) j

/-- **`RT.HardBooked` along the rule's run from the prefix.** -/
theorem hardBooked_ruleRun (hP : P.Valid) (j : ℕ) :
    RT.HardBooked n.τ0 ω o (runX P par D gate n ω o plus j).st :=
  (hardInv_ruleRun D gate hP j).ord

/-! ## The consumers, at the rule's parameters -/

section Cons
variable (bp : BoxPar)

/-- `withRq` changes only the radius field: it is valid with `P`. -/
theorem withRq_valid (hP : P.Valid) : (RT.withRq bp P ω o).Valid :=
  ⟨hP.three_le_s, hP.one_le_a0, hP.a_mono, hP.a_step, hP.β_pos, hP.β_lt_one, hP.δaux_pos,
    hP.δaux_le_one, hP.Cph, hP.Ksh, hP.Cres, hP.Cref, hP.κ_pos, hP.one_lt_B, hP.ε_pos, hP.ε_lt_one⟩

/-- **`τ_0 ≤ rq`** for every record along the rule's run at `withRq` (so `0 < rq`, the hypothesis
of `PNH4.H4` and `PZT2g.T2g`). -/
theorem rq_ge_ruleRun (hP : P.Valid) (hτ : 0 < n.τ0) (j : ℕ)
    (i : (runX (RT.withRq bp P ω o) par D gate n ω o plus j).st.ord.idx) :
    n.τ0 ≤ (RT.withRq bp P ω o).rq L (runX (RT.withRq bp P ω o) par D gate n ω o plus j).st.part
      ((runX (RT.withRq bp P ω o) par D gate n ω o plus j).st.ord.entry i).book
      (runX (RT.withRq bp P ω o) par D gate n ω o plus j).st.k :=
  (RT.window_pos_of_hard (bp := bp) (P := P) hτ hP.ε_pos
    (hardBooked_ruleRun D gate (withRq_valid bp hP) j) i).1

/-- **The window is positive** for every record along the rule's run at `withRq`:
`τ_0 ε^{κ p_g} ≤ δ_g`, `0 < δ_g`, and the pass's `f` is Lean's `fδ` at `δ_g`. -/
theorem win_pos_ruleRun (hP : P.Valid) (hτ : 0 < n.τ0) (j : ℕ)
    (i : (runX (RT.withRq bp P ω o) par D gate n ω o plus j).st.ord.idx) :
    n.τ0 * P.δ ((runX (RT.withRq bp P ω o) par D gate n ω o plus j).st.ord.entry i).grade ≤
        Weak.win (RT.withRq bp P ω o) (runX (RT.withRq bp P ω o) par D gate n ω o plus j).st i ∧
      0 < Weak.win (RT.withRq bp P ω o) (runX (RT.withRq bp P ω o) par D gate n ω o plus j).st i ∧
      Weak.fd (RT.withRq bp P ω o) (runX (RT.withRq bp P ω o) par D gate n ω o plus j).st i =
        P.χ.fδ (Weak.win (RT.withRq bp P ω o)
          (runX (RT.withRq bp P ω o) par D gate n ω o plus j).st i) := by
  have hH : RT.HardBooked n.τ0 ω o (runX (RT.withRq bp P ω o) par D gate n ω o plus j).st :=
    hardBooked_ruleRun D gate (withRq_valid bp hP) j
  obtain ⟨-, h2, h3⟩ := RT.window_pos_of_hard (bp := bp) (P := P) hτ hP.ε_pos hH i
  exact ⟨RT.window_ge_of_hard hτ.le hP.ε_pos hH i, h2, h3⟩

end Cons

end PX.SH
