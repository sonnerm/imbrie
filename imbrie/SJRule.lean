import imbrie.SJParams
import imbrie.RTWindow

/-! # SJ · the joined theorem at the rule's window (`RT.withRq`)

Finding G1 of the reader of decision T: `Valid`, `Small`, `Compat`, `Sched`, `SB.Hyp`,
`StartInv` do not read `P.rq`, so `ruleRunS_inv` and `start_inv` hold for every window factor;
"the rule's run" is the instantiation `P := RT.withRq bp P₀ ω o` with the run's own sample `ω`
and offset `o`. Here:

* the transfer lemmas `withRq_valid`, `_small`, `_compat`, `_sched`, `_hyp` (field by field);
* `start_withRq`: the prefix's start does not read `rq`;
* **`rule_run_from_prefix`**: at `withRq bp P ω o`, from `SB.start`, with the rule's gate
  `RP.ruleGate bp (withRq …) ω o`, the conclusion of `ruleRunS_inv` at every step, and the window
  of every ordinary record at every step is `RP.thrG bp P ω o` of the current register. -/

noncomputable section
open scoped Classical

namespace PX.SJ

open MBL ImbrieModel PX.PW PX.RS PX.RP PX.SB PX.RT
open Birth.Stage (Numerics)

section Transfer
variable (bp : BoxPar) (P : Params) (ω : Disorder) (o : ℤ)

theorem withRq_valid (h : P.Valid) : (withRq bp P ω o).Valid :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14, h.15, h.16⟩

theorem withRq_small {θ : ℝ} (h : P.Small θ) : (withRq bp P ω o).Small θ :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩

theorem withRq_compat {K : Count.Consts} (h : P.Compat K) : (withRq bp P ω o).Compat K := h

theorem withRq_sched {par : PP.RegParams} (h : Sched P par) : Sched (withRq bp P ω o) par :=
  ⟨h.1, h.2⟩

/-- `Hyp` transfers to `withRq` at any sample `ω'` of the window (here used with `ω' = ω`). -/
theorem withRq_hyp {par : PP.RegParams} {n : Numerics} {C : ℝ} {ω' : Disorder}
    (h : Hyp P par n C ω') : Hyp (withRq bp P ω o) par n C ω' :=
  ⟨withRq_valid bp P ω o h.valid, withRq_sched bp P ω o h.sched, h.eps, h.tau_pos, h.tau_le,
    h.kpre, h.cinvt, h.unit, h.C_nonneg, h.profile, h.small⟩

theorem atom_withRq (n : Numerics) (L : ℕ) : atom (withRq bp P ω o) n ω o L = atom P n ω o L := by
  funext j; rcases j with j | j <;> rfl

theorem startSt_withRq (n : Numerics) (L : ℕ) (plus : Config L) :
    startSt (withRq bp P ω o) n ω o L plus = startSt P n ω o L plus := by
  unfold startSt; rw [atom_withRq]; rfl

/-- **The prefix's start state does not read `rq`** (not by `rfl` as a whole: the elaborator times
out; field by field it is). -/
theorem start_withRq (n : Numerics) (L : ℕ) (par : PP.RegParams) (plus : Config L) :
    start (withRq bp P ω o) n ω o L par plus = start P n ω o L par plus := by
  unfold start
  congr 1
  exact startSt_withRq bp P ω o n L plus

end Transfer

/-- **The rule's run with the rule's window, from the prefix's start.** Parameters
`withRq bp P ω o` for the run's own sample `ω` and offset `o`, the rule's gate; under `Hyp`,
`Small`, `Compat` of `P`: after `j` steps the conclusion of `ruleRunS_inv`, and the window of
every ordinary record is `thrG = r_{Q_g} ε^{κ p_g}` of the current register. -/
theorem rule_run_from_prefix (bp : BoxPar) {P : Params} {par : PP.RegParams} {n : Numerics}
    {C : ℝ} {ω : Disorder} {o : ℤ} {L : ℕ} (plus : Config L) (D : Diag L)
    (θ0 : ℝ) (K : Count.Consts) (h : Hyp P par n C ω) (hSm : P.Small θ0) (hK : P.Compat K)
    (j : ℕ) :
    let Pr := withRq bp P ω o
    let gate : GateRule L := ruleGate bp Pr ω o
    let Y0 := start Pr n ω o L par plus
    let R0 := startReg Pr n ω o L par
    (runStW Pr par D gate Y0 R0 j).1.st.k = j + 1 ∧
    GInv Pr ω o (runStW Pr par D gate Y0 R0 j).1 ∧
    RInv par (runStW Pr par D gate Y0 R0 j).1 (runStW Pr par D gate Y0 R0 j).2 ∧
    PP.WFReg par j (runStW Pr par D gate Y0 R0 j).2 ∧
    IsGated Pr (ruleDataG Pr par D gate (gpassZ Pr) (runStW Pr par D gate Y0 R0 j).1
      (runStW Pr par D gate Y0 R0 j).2) ∧
    safeDataZ Pr par D gate (runStW Pr par D gate Y0 R0 j).1 (runStW Pr par D gate Y0 R0 j).2 =
      ruleDataG Pr par D gate (gpassZ Pr) (runStW Pr par D gate Y0 R0 j).1
        (runStW Pr par D gate Y0 R0 j).2 ∧
    ∀ i, Weak.win Pr (runStW Pr par D gate Y0 R0 j).1.st i =
      thrG bp P ω o (runStW Pr par D gate Y0 R0 j).2 (runStW Pr par D gate Y0 R0 j).1.st i := by
  intro Pr gate Y0 R0
  have H := run_from_prefix (o := o) plus D gate θ0 K (withRq_hyp bp P ω o h)
    (withRq_small bp P ω o hSm) (withRq_compat bp P ω o hK) j
  exact ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2,
    fun i => win_withRq_eq_thrG H.2.2.1 i⟩

end PX.SJ
