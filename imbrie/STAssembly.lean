import imbrie.STWitness

/-! # ST · the rule's run from the prefix at the legal parameter set, witness

`rule_run_legal_witness` (= `run_witness_SJ`): at `withRq bp PSJ ω1 0`, `parS`, `nSJ`, the rule's
gate, from `SB.start`, the ledger is nonempty at `ω1`, `L = 1`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.ST

open MBL PX.RS PX.RP PX.RT PX.SL

/-- **The witness at the legal parameter set** (`run_witness_SJ`): at `ω1`, `L = 1`, `o = 0`, step 0,
the ledger holds an ordinary record with nonzero operator, grade `a_0 = 16`,
selected, crowded, cap 1, not long, short, `g^d ≠ 0`, `g^off = 0`, `τ_0 ≤ rq`, positive window;
`HardBooked`. -/
theorem rule_run_legal_witness (bp : BoxPar) (plus : Config 1) (D : Diag 1) :
    let Pr := withRq bp PSJ SJ.ω1 0
    let X := SH.runX Pr parS D (ruleGate bp Pr SJ.ω1 0) nSJ SJ.ω1 0 plus 0
    RT.HardBooked nSJ.τ0 SJ.ω1 0 X.st ∧
    ∃ i : X.st.ord.idx,
      (X.st.ord.entry i).op ≠ 0 ∧ (X.st.ord.entry i).grade = Pr.a 1 ∧
      i ∈ Weak.sel Pr X.st ∧ Weak.Crowded Pr X.st i ∧ (∀ t, Weak.cap Pr X.st i t = 1) ∧
      ¬ Weak.IsLong Pr X.st i ∧ i ∈ Weak.short Pr X.st ∧
      Weak.gd X.st i ≠ 0 ∧ Weak.goff X.st i = 0 ∧
      nSJ.τ0 ≤ Pr.rq 1 X.st.part (X.st.ord.entry i).book X.st.k ∧
      0 < Weak.win Pr X.st i :=
  run_witness_SJ bp plus D

end PX.ST
