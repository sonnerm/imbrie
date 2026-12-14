import imbrie.QUP4Mat

/-! # QFGeoSumStep · the pending norms stay summable through a strong step (probe `geo-r2-sum`, part (a))

QA workflow, geo, round 2 (Sonnet worker `geo-r2-sum`). New file; no existing file edited.

The output state of a gated step (`PX.PW.GData.outSt`, hence `QUO2aRun.outR g cn` for every table mode `cn`) has
for pending ledger the records `g.Stay = {q // g.asgQ q = none ∧ g.rel q = false}` of the input, each carried by
`op ↦ T op T*` with `T = g.Tall` unitary. So its pending norms are a subfamily of the input's, each not larger. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace QFGeoSumStep

open MBL PX PX.PW

variable {L : ℕ}

/-- **(a) Summability of the pending norms is kept by a gated step, for every table mode.** -/
theorem summable_pend_outR {Z : GState L} (g : GData Z) (cn : g.tIdx → Bool)
    (h : Summable fun q => ‖(Z.st.pend.entry q).op‖) :
    Summable fun q => ‖((QUO2aRun.outR g cn).st.pend.entry q).op‖ := by
  have h1 : Summable fun q : g.Stay => ‖(Z.st.pend.entry q.1).op‖ := h.subtype _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) h1
  change ‖(g.Tall : Op L) * (Z.st.pend.entry q.1).op * star (g.Tall : Op L)‖ ≤ _
  exact QUP4Mat.norm_conj_le g.Tall.2 _

/-- The step of the formal run, at the rotations `t`. -/
theorem summable_pend_stepDataT (P : Params) {Z : GState L} (R' : PP.Reg) (bs : List QUO2aRun.Trip)
    (t : Fin bs.length → Matrix.unitaryGroup (Config L) ℂ) (cn : (QUO2aRun.stepDataT P Z R' bs t).tIdx → Bool)
    (h : Summable fun q => ‖(Z.st.pend.entry q).op‖) :
    Summable fun q => ‖((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.pend.entry q).op‖ :=
  summable_pend_outR _ cn h

end QFGeoSumStep
