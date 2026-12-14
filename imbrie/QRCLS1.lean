import imbrie.QRCLSPersist
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price

/-! # QRCLS1 · the witness's stored cells are pairwise disjoint (`cells_disj`)

Round of 2026-12-09, item 3 of `QRCLS_workorder.md`. Log: `QR_CLS1_log.md`.

The rest of this file (the collar cell cover at clock 1: the shadow at the pass of clock `0` and the reduction
`cellCover1_of_shadow`, `collarCellCoverAt1_of_shadow`, `collarCellCoverAtg1_of_shadow`, `y_promote` and the
interval geometry) had no user and is in `imbrie_attic/_removed_decls/QRCLS1.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRCLS1

open ImbrieModel PX QPRun QPT1Def QPT1Price QPRLT1
open QRCLS

section Run
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {ω : Disorder} {μ : ℤ → Bool}
  {H : I1Hist.Hist} {e : CD.Key} {r : RowKey} {j : ℕ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}

/-- The witness's stored cells at clock `s` are pairwise disjoint. -/
theorem cells_disj (hW : RowWit F par' γ L e r ω H μ j) (s : ℕ) :
    (runT F par' γ L ω μ H s).F.cells.Pairwise (fun c c' => ¬ c.Meets c') := by
  rw [(runT_kF hW s).2]
  exact (I1Geom.fwf (QUGSep.admG_wit hW) s).cells_disjoint

end Run

end QRCLS1
