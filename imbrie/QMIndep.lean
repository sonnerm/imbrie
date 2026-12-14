import imbrie.QMCoords
import imbrie.QMLaw

/-!
# QMIndep: the field `indep` of `CDTarget.MachineReadout` from locality of the events

Core of `imbrie/machine_readout_run.md` at `17a2a67`, §2.2 row `indep` (line 108: "HERE,
unconditionally (Lemma M1 with Lemma B1)") and §4 "Use" of Lemma M1 (line 243: "one lemma
`indep_of_cylinders` about `law P`, after which the instance supplies 'cylinder' per member");
`imbrie/state_of_proof.md` §5 row L7 (line 528: "`indep` could be done now").

* **`indep_of_cylinders`**: for every `DisorderLaw P` and every `Ev : ℕ → Key → Set Disorder` with
  `∀ L e, DependsOnCoords (Ev L e) (coords e)` (each event depends only on the field, transverse
  field and bond of the sites of its key's box), the field `indep` of `MachineReadout` holds,
  verbatim. No measurability of any event.
-/

set_option autoImplicit false

noncomputable section
open ImbrieModel QMLaw QMCoords ImbrieModel.CD

namespace QMIndep

/-- **`indep` from locality** (Lemma M1 for the machine): the type of the conclusion is the field
`MachineReadout.indep` verbatim. -/
theorem indep_of_cylinders (P : DisorderLaw) (Ev : ℕ → Key → Set Disorder)
    (hEv : ∀ L e, DependsOnCoords (Ev L e) (coords e)) :
    ∀ L (S : Finset Key), (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Disjoint (box e) (box e')) →
      law P (⋂ e ∈ S, Ev L e) ≤ ∏ e ∈ S, law P (Ev L e) :=
  fun L S hS => law_iInter_le_prod P S coords (Ev L)
    (fun e he e' he' hne => disjoint_coords (hS e he e' he' hne)) (fun e _ => hEv L e)

end QMIndep
