import imbrie.I1QNat
import imbrie.RTWindow
import imbrie.SLLegal

/-! # I1QLegal · roster metadata at the legal set (stage Q-4)

Round `i1c`, worker Z3. Log `I1Q_log.md` §Q-4.

At the legal set `SL.PSJ` (`k_c = 1`: crowded records from PX clock 1, `PSJ_crowded`), the
parameters of a sample are `withRq bp PSJ ω o`, which differ between samples only in the window
`rq` (a function of `ω` through the box radius): `sameMeta_withRq` (`rfl`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1QLegal

open ImbrieModel PX PX.RP PX.RT PX.SL I1QNat

/-- **`withRq` changes only the window**: the roster numbers of two samples agree. -/
theorem sameMeta_withRq (bp : BoxPar) (P : Params) (ω ω' : Disorder) (o : ℤ) :
    SameMeta (withRq bp P ω o) (withRq bp P ω' o) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The legal set is crowded from PX clock 1, so the admission test is live there. -/
theorem PSJ_crowded : PSJ.kc = 1 :=
  (legal_params (fun _ => 0, (fun _ => 0, fun _ => 0))
    ⟨fun _ => by simp only [transverse, abs_zero, zero_le_one],
     fun _ => by simp only [field, abs_zero, zero_le_one],
     fun _ => by simp only [bond, abs_zero, zero_le_one]⟩).2.2.2.2.2.2.2.2.1

end I1QLegal
