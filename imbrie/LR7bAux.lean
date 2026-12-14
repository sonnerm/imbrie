import imbrie.FCGenHyp

/-! # LR7bAux · `FC.LegalRunHyp` preservation under `RT.withRq`

Log `LR_B_log.md`. `legalRunHyp_withRq`: `RT.withRq` changes only `rq`, so it preserves `FC.LegalRunHyp`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.LR

open ImbrieModel PX
open Birth.Stage (Numerics)

/-! ## `withRq` keeps the parameter bundles -/

theorem legalRunHyp_withRq (bp : RP.BoxPar) (ω : Disorder) (o : ℤ) {P : Params} {par : PP.RegParams}
    {n : Numerics} {C θ0 β' : ℝ} {K : Count.Consts} (h : FC.LegalRunHyp P par n C θ0 β' K) :
    FC.LegalRunHyp (RT.withRq bp P ω o) par n C θ0 β' K where
  valid := SJ.withRq_valid bp P ω o h.valid
  sched := SJ.withRq_sched bp P ω o h.sched
  eps := h.eps
  tau_pos := h.tau_pos
  tau_le := h.tau_le
  kpre := h.kpre
  profile := h.profile
  small := h.small
  cpre := h.cpre
  small_θ := SJ.withRq_small bp P ω o h.small_θ
  compat := SJ.withRq_compat bp P ω o h.compat
  β'_pos := h.β'_pos
  cph := h.cph
  beta := h.beta
  ksh := h.ksh
  margin := h.margin
  eps_aux := h.eps_aux
  crowd_small := h.crowd_small
  series := h.series
  series_sum := h.series_sum
  budget := h.budget

end PX.LR
