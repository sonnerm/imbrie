import imbrie.QFEgNeed

/-! # Positive atom set and correspondence-independent positive readout

The total positive contribution is independent of the correspondence.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

open PX PX.PW
namespace QAGauge

variable {L : ℕ} {ρ : QPFRow.FormalRow} {w w' : I1WRun.WSt ρ.L}

def posSet (Y : GState L) : Finset Y.st.aIdx :=
  Finset.univ.filter fun j => (Y.st.atom j).IsPos

theorem mem_posSet {Y : GState L} {j : Y.st.aIdx} : j ∈ posSet Y ↔ (Y.st.atom j).IsPos :=
  (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))

theorem posSet_move (E : I1RLDefs.LocIso (QUNear.UL ρ.L) w.Y w'.Y) :
    ∑ j ∈ posSet w.Y, QFEgNeed.dRow (ρ := ρ) w w' E j =
      QFGeoExit.rowC ρ w.Y.st.plus (∑ j ∈ posSet w'.Y, (w'.Y.st.atom j).op) -
        QFGeoExit.rowC ρ w.Y.st.plus (∑ j ∈ posSet w.Y, (w.Y.st.atom j).op) := by
  rw [QFGeoExit.rowC_sum,QFGeoExit.rowC_sum]
  unfold QFEgNeed.dRow
  rw [Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_equiv (QUNear.eaU E) (fun j => ?_) (fun _ _ => rfl)
  have eq : ∀ (Y : GState ρ.L) (i : Y.st.aIdx), i ∈ posSet Y ↔ QUCore.HighPos Y.st 0 i := by
    intro Y i
    rw [mem_posSet]
    simp [Atom.IsPos,QUCore.HighPos]
  rw [eq,eq,QRS4C.highPos_eaU]

end QAGauge
