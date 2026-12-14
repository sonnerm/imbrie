import imbrie.FCStart
import imbrie.I1QRel
import imbrie.I1YDefs

set_option autoImplicit false

noncomputable section

namespace PX.LR

open MBL ImbrieModel I1YDefs
open Birth.Stage (Numerics)

variable {L : ℕ}

theorem rosterView_fstartY (P : Params) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (plus : Config L) :
    I1ZDefs.rosterView (FC.fstartY P n μ ω o L plus) = rosterRY P μ o L plus := rfl

theorem sameRoster_fstartY_aux {P P' : Params} (hK : SB.K P = SB.K P') {n n' : Numerics} {μ μ' : ℤ → Bool}
    {ω ω' : Disorder} {o : ℤ} {plus : Config L} (hμ : ∀ i : Fin L, μ (o + i.val) = μ' (o + i.val)) :
    I1QRel.SameRoster (FC.fstartY P n μ ω o L plus) (FC.fstartY P' n' μ' ω' o L plus) := by
  refine I1QRel.sameRoster_of_eq ?_
  rw [rosterView_fstartY, rosterView_fstartY]
  exact rosterRYof_congr L (yOut_congr L hK hμ) (yOrigs_congr L hK hμ) _ _ plus

end PX.LR
