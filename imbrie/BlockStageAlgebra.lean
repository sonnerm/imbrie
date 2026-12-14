import imbrie.PrefixWords

noncomputable section
open MBL Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace ImbrieModel.BlockStage
open BoundedMBL.Interaction (ad)
open GraphRotation.ConnectorGraded.Exact (defectSum)
variable {L : ℕ}

def act (A X : Op L) := exp A * X * exp (-A)

/-- Common exact-update algebra. The list implementation supplies the convergent correction
and the split of the old operator. The frozen reference may already contain promoted terms. -/
theorem transported_step (A E O T high pending X correction : Op L)
    (split : X = E+O+T+high+pending)
    (series : correction = act A (E+O+T) - (E+T) - defectSum A (ad A E+O)) :
    act A X = correction + (E+T) + defectSum A (ad A E+O) + act A high + act A pending := by
  have distribute (V W : Op L) : act A (V+W) = act A V + act A W := by simp [act,mul_add,add_mul]
  rw [split,distribute,distribute,series]
  abel

end ImbrieModel.BlockStage
