import imbrie.LR1Aux
import imbrie.LR2Aux

/-! # LRStart · the start of the canonical run under Lemma RL (items LR1, LR2; (R2))

Round LR (designer): statements frozen in `LR_workorder.md`; all proved (LR1 `LR1Aux`, LR2 `LR2Aux`).

(R2) with the (ZN) start `FC.fstartY`: its names (the paper's roster, syntactic weights) read the mask on `Λ` and
`SB.K P` only, never the sample `ω` (`I1YDefs.yOut_congr`, `yOrigs_congr`). LR1: masks agreeing on `Λ` give
`SameRoster` starts, hence `LocRel K` for every `K`, at **any** two samples. LR2: masks agreeing on `Q` only give
`LocRel` on the sites at distance `≥ r` inside `Q`, for one margin `r` (the reach of the prefix roster).
-/

set_option autoImplicit false

noncomputable section

namespace PX.LR

open MBL ImbrieModel PX
open Birth.Stage (Numerics)

variable {L : ℕ}

/-- **LR1. The canonical start is sample-free on names**: two parameter sets with the same number of prefix
stages, any numerics, any samples, masks agreeing on `Λ`: the starts have the same roster. -/
theorem sameRoster_fstartY {P P' : Params} (hK : SB.K P = SB.K P') {n n' : Numerics} {μ μ' : ℤ → Bool}
    {ω ω' : Disorder} {o : ℤ} {plus : Config L} (hμ : ∀ i : Fin L, μ (o + i.val) = μ' (o + i.val)) :
    I1QRel.SameRoster (FC.fstartY P n μ ω o L plus) (FC.fstartY P' n' μ' ω' o L plus) :=
  sameRoster_fstartY_aux hK hμ

/-- LR1, `LocRel` form. -/
theorem locRel_fstartY {P P' : Params} (hK : SB.K P = SB.K P') {n n' : Numerics} {μ μ' : ℤ → Bool}
    {ω ω' : Disorder} {o : ℤ} {plus : Config L} (hμ : ∀ i : Fin L, μ (o + i.val) = μ' (o + i.val))
    (K : Finset (Fin L)) :
    I1RLDefs.LocRel K (FC.fstartY P n μ ω o L plus) (FC.fstartY P' n' μ' ω' o L plus) :=
  I1RLDefs.locRel_of_sameRoster (sameRoster_fstartY hK hμ) K

/-- **LR2. Masks agreeing on `Q` only: the start's names at distance `≥ r` inside `Q` agree**, for one margin
`r` that depends on neither `L`, the masks, the samples, `o`, `plus` nor `Q`. -/
theorem startReach_exists (P P' : Params) (hK : SB.K P = SB.K P') (hm : I1QNat.SameMeta P P') :
    ∃ r : ℕ, StartReach P P' r :=
  LR2.startReach_exists_aux P P' hK hm

end PX.LR
