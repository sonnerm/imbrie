import imbrie.QAGaugeTrackMotion
import imbrie.QAGaugePositiveRead

/-! # Partitioning readout atoms into tracked, untracked nonpositive, and positive sets -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX.PW

namespace QAGauge.Track

variable {L : ℕ} {Z : GState L} {ρ : QPFRow.FormalRow} {w w' : I1WRun.WSt ρ.L}

def rest (a : Track Z) : Finset Z.st.aIdx :=
  Finset.univ.filter fun i => ¬a.pick i ∧ ¬ (Z.st.atom i).IsPos

def selected (a : Track Z) : Finset Z.st.aIdx :=
  Finset.univ.filter a.pick

theorem read_all {a : Track w.Y} (h : a.NonPos) (E : I1RLDefs.LocIso (QUNear.UL ρ.L) w.Y w'.Y) :
    QPFRow.readG ρ w' - QPFRow.readG ρ w = (∑ i ∈ a.selected, QFEgNeed.dRow (ρ := ρ) w w' E i) +
      (∑ i ∈ a.rest, QFEgNeed.dRow (ρ := ρ) w w' E i) +
        ∑ i ∈ posSet w.Y, QFEgNeed.dRow (ρ := ρ) w w' E i := by
  rw [QFEgNeed.read_sub_eq w w' E,selected,rest,posSet,Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : a.pick i
  · simp [hi,h i hi]
  · by_cases hp : (w.Y.st.atom i).IsPos <;> simp [hi,hp]

end QAGauge.Track
