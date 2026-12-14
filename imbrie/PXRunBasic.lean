import imbrie.PXInvGF
import imbrie.PXRunNeutral

/-! Run level: graded finiteness at every clock. -/

namespace PX
open ImbrieModel

section RunLevel
variable {P : Params} {ω : Disorder} {o : ℤ}

theorem NRun.gradedFinite {L : ℕ} (R : NRun P ω o L) (k : ℕ) : (R.st k).GradedFinite := by
  induction k with
  | zero => rw [R.init]; exact init_gradedFinite P ω o L R.plus
  | succ k ih =>
    rw [R.next]
    exact (R.step k).gradedFinite_out (Weak.gradedFinite_inter P _ ih)

end RunLevel
end PX
