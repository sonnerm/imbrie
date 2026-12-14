import Mathlib.Basic.Real.Basic

/-! # QUCovWeight · `Copy` and `erasedN`

Round QA, work against upstream (2026-12-07), allocation goal 4 (prefix `QUCov`, tag T2Cb). Log:
`imbrie/QP_T2Cb_log.md` in `mblproof-i1`.

Defines the inverse-copy record `Copy` (actual denominator `F`, window `δ`, grade `n_h`, kept or
erased by the Y selection) and the erased-grades list `erasedN`. -/

set_option autoImplicit false

open scoped Classical

namespace QUCovWeight

/-- An inverse copy of a term: actual denominator `F`, window `δ`, grade `n_h`, kept or erased. -/
structure Copy where
  F : ℝ
  δ : ℝ
  nh : ℕ
  kept : Bool

/-- The grades of the erased copies. -/
def erasedN (cs : List Copy) : List ℕ := (cs.filter fun c => !c.kept).map Copy.nh

end QUCovWeight
