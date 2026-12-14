import imbrie.I1JPass
import imbrie.STAssembly

/-! # I1JAgree · no-refusal along the rule's run and non-vacuity at the legal set (stage J-3)

Round `i1c`, worker Z4. Log `I1J_log.md` §J-3.

* **`NoRefRun`**: at every step before `j` the rule refuses no record of the actual state
  (`∀ i, ¬ Weak.IsLong P X_i i`).
* **`nv_legal_crowded`**: at the legal set the hypothesis is not idle: at `SJ.ω1` the actual state
  after step 0 holds a selected crowded record (`PX.ST.rule_run_legal_witness`), which is short for
  the rule and for (f3), and the two passes agree on that state. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1JAgree

open MBL PX I1JPass

variable {L : ℕ}

/-! ## The general statement -/

/-- **(NR) along the rule's actual run, in the form Lean has it**: at every step before `j`, the
rule refuses no record of the actual state (`Weak.IsLong` false everywhere). -/
def NoRefRun (P : Params) (par : PP.RegParams) (D : RS.Diag L) (gate : RS.GateRule L)
    (Y0 : PW.GState L) (R0 : PP.Reg) (j : ℕ) : Prop :=
  ∀ i < j, NoRef P (RP.runStW P par D gate Y0 R0 i).1.st

/-! ## The hypothesis is not idle at the legal set -/

/-- **Non-vacuity of J-3 at the legal set**: at the unit-box sample `SJ.ω1` (`L = 1`, `o = 0`), the
actual state after step 0 holds a selected **crowded** record that is short for the rule and for
(f3); the rule refuses no record there; and the two passes agree on that state. -/
theorem nv_legal_crowded (bp : RP.BoxPar) (plus : Config 1) (D : RS.Diag 1) :
    let Pr := RT.withRq bp SL.PSJ SJ.ω1 0
    let Y := SH.runX Pr SL.parS D (RP.ruleGate bp Pr SJ.ω1 0) SL.nSJ SJ.ω1 0 plus 0
    (∃ i : Y.st.ord.idx, i ∈ Weak.sel Pr Y.st ∧ Weak.Crowded Pr Y.st i ∧
      i ∈ Weak.short Pr Y.st ∧ i ∈ short Pr Y.st (IsLongF Pr Y.st)) ∧
      NoRef Pr Y.st ∧ gpassF Pr Y = RP.gpassZ Pr Y := by
  intro Pr Y
  have hNR : NoRef Pr Y.st := fun k => SL.legal_not_isLong bp SJ.ω1 SJ.ω1_unit plus D 0 k
  obtain ⟨-, i, -, -, hsel, hc, -, -, hshort, -⟩ := PX.ST.rule_run_legal_witness bp plus D
  refine ⟨⟨i, hsel, hc, hshort, Finset.mem_filter.2 ⟨hsel, not_isLongF_of_not_isLong Pr (hNR i)⟩⟩,
    hNR, gpassF_eq_of_noRef Pr hNR⟩

end I1JAgree
