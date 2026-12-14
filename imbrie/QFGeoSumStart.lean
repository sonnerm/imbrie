import imbrie.FCStart
import imbrie.I1ZDefs
import imbrie.I1ZSkel

/-! # QFGeoSumStart · the pending norms of the canonical start are summable at EVERY mask (probe `geo-r2-sum`, part (b))

QA workflow, geo, round 2 (Sonnet worker `geo-r2-sum`). New file; no existing file edited.

`PX.SB.prun_spec` (`SBStart.lean:483`) is stated for every mask `μ`: each pending origin of the prefix run has a family
whose terms are summable in norm. `SBStart.w_pend_sum` uses it at the sample's own mask only. The pending ledger of
`FC.startStYm P n μ ω o L plus` is the live part of the roster index `PendIdxR (sOrigsYm P μ o L)`, read through the
family isomorphisms `origOLYm`, so its norms are those of the prefix families, reindexed and restricted. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace QFGeoSumStart

open MBL ImbrieModel PX PX.SB I1ZSkel I1ZDefs PX.FC
open Birth.Stage (Numerics)

variable (P : Params) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (L : ℕ)

/-- **The norms of the values of all pending roster names are summable**, at every mask. -/
theorem summable_pendTermYm :
    Summable fun q : PendIdxR (sOrigsYm P μ o L) => ‖(pendTermYm P n μ ω o L q).value‖ := by
  have h3 := prun_spec P.χ n (K P) μ P.γ ω o L (K P)
  rw [List.forall₂_iff_get] at h3
  obtain ⟨hlen, hrel⟩ := h3
  refine (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).2 ⟨fun r => ?_, Summable.of_finite⟩
  have hs := (hrel (origIdxYm P n μ ω o L r).1 (origIdxYm P n μ ω o L r).2
    (hlen ▸ (origIdxYm P n μ ω o L r).2)).2.2.1
  have hs' := ((((origOLYm P n μ ω o L).get (origIdxYm P n μ ω o L r)).e.symm).summable_iff
    (f := fun i => ‖((((origsYm P n μ ω o L).get (origIdxYm P n μ ω o L r)).fam.term i).value)‖)).2 hs
  exact hs'.subtype _

/-- **(b) The pending ledger of the canonical start has summable norms**, at every mask `μ`. -/
theorem summable_pend_startStYm (plus : Config L) :
    Summable fun q => ‖((startStYm P n μ ω o L plus).pend.entry q).op‖ :=
  (summable_pendTermYm P n μ ω o L).subtype _

/-- The same for the formal start `FC.fstartY`. -/
theorem summable_pend_fstartY (plus : Config L) :
    Summable fun q => ‖((fstartY P n μ ω o L plus).st.pend.entry q).op‖ :=
  summable_pend_startStYm P n μ ω o L plus

end QFGeoSumStart
