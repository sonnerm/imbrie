import imbrie.QAEncoderDirect
import imbrie.QFEgAs
/-! # Both histories are admissible at the same clock -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace QAAligned

variable {ρ : QPFRow.FormalRow} {x y : ρ.κ → ℝ} {N : ℕ}

theorem ok (hx : QFInrRegDef.RowRegII ρ x N) (hy : QFInrRegDef.RowRegII ρ y N) :
    (pair ρ x y).OK N := by
  have hA := fun j (h : j ≤ N) => QFEgAs.okRun_of_regII ρ hx (QPFRow.ownG ρ x) (fun _ _ => false) h
  have hB := fun j (h : j ≤ N) => QFEgAs.okRun_of_regII ρ hy
    (QPFRow.gaugeProvG ρ ρ.tst (QPFRowGen.pvAG ρ) x y) (fun _ _ => false) h
  exact ⟨fun j hj => (hA j hj.le).1, fun j hj => (hB j hj.le).1,
    fun j hj => (hA j hj.le).2.1, fun j hj => (hB j hj.le).2.1,
    fun j hj => (hA j hj.le).2.2, fun j hj => (hB j hj.le).2.2⟩

end QAAligned
