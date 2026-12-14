import imbrie.QFGeoSumStart
import imbrie.QPFRow

/-! # QFGeoSum · the fields `sumA`, `sumB` of `QFGeoS2TDef.S2ResT` hold on every real run (probe `geo-r2-sum`)

QA workflow, geo, round 2 (Sonnet worker `geo-r2-sum`). New file; no existing file edited. Verdict: **proved at the
run level, at the identity filter, for every frame tuple**, with no hypothesis beyond the row itself.

Chain: the start's pending norms are summable at every mask (`QFGeoSumStart`, from `SBStart.prun_spec`); the completed
pass keeps summability (`QFGeoSumPass`, exponential series over the finite shell set); a strong step keeps it
(`QFGeoSumStep`, a conjugated subfamily). Induction on the clock gives it for `stZF`, hence for `zF`.

Kept here: `summable_start`. The run-level theorems `summable_stZF`, `summable_zF`, `summable_zF_id`, `sumA_id`,
`sumB_id` were removed as unused in the restructure of 2026-12-11; with them `QFGeoSumPass` and `QFGeoSumStep` are
no longer imported by anything. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace QFGeoSum

open QPFRow

variable {ρ : FormalRow}

/-- **(b) at a row**: the pending ledger of the canonical start `QPFRow.start ρ y` has summable norms. -/
theorem summable_start (y : ρ.κ → ℝ) :
    Summable fun q => ‖((QPFRow.start ρ y).st.pend.entry q).op‖ :=
  QFGeoSumStart.summable_pend_fstartY _ _ _ _ _ _ _

end QFGeoSum
