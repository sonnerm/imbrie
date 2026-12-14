import imbrie.QAGaugeCore
import imbrie.QPT2CatDef
import imbrie.QFEtStart

/-! # Initial bare terms as diagonal sample functions

Expresses the clock-zero bare terms as diagonal matrices of sample values
and bounds their two-sample difference.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator

open Matrix PX

namespace QAGauge
open QPT2Cat QFEtStart

section Bare

variable {L : ℕ} {Q : Finset ℤ} {x y : crd Q → ℝ}

theorem bare_sample (z : crd Q → ℝ) (src : Fin L ⊕ Fin (L+1)) :
    bareTerm (ofSample Q z) 0 src =
      diagonal (fun s => ((sampleVal Q z (bareC src) * spinFactor s src : ℝ) : ℂ)) := by
  rcases src with i | k
  · simp only [bareTerm,zero_add,QFEgLd.field_ofSample,bareC,spinFactor,sampleVal]
    rfl
  simp only [bareTerm,zero_add,bond_sample,bareC,spinFactor,mul_assoc]

theorem bare_move_sample (src : Fin L ⊕ Fin (L+1)) :
    ‖bareTerm (ofSample Q y) 0 src - bareTerm (ofSample Q x) 0 src‖ ≤
      |sampleVal Q x (bareC src) - sampleVal Q y (bareC src)| := by
  rw [bare_sample,bare_sample]
  refine norm_diag_sub_le _ _ (abs_nonneg _) fun s => ?_
  rw [← sub_mul,abs_mul,abs_sub_comm]
  exact mul_le_of_le_one_right (abs_nonneg _) (spinFactor_le _ _)

end Bare

end QAGauge
