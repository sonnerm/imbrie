import imbrie.QFGeoHA
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPFRowRad
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QRM12N
import imbrie.QUO2aRun

/-! # QFGeoAuditR2 · geo round 2, lead's audit: the clocked group homogeneity (re-freeze of `HomGrp`), and the
junction of the round's two closed pieces

QA workflow, geo, round 2, Fable lead (audit call). Log: `imbrie/QF_GEO_log_r2F.md` part B. New file; no existing
file edited.

**Why the re-freeze.** `QFGeoHomGrp.HomCrossStmt` (my freeze of the planning call) asks homogeneity at every
frozen birth `kb` of the row of `v` nested in the box of the own core `bw` of a row `w` of the group. The worker's
reduction of the gauge half (`QFGeoHA.homGaugeCross_of_facts`) and round 1's locality leaf at `w` both read the
run of `w` below the clock of `w`, so they deliver the statement only for `kb.1 < (c.rows.get w).t`; the membership
`kb ∈ IxG ρ_v` gives `kb.1 < (c.rows.get v).t` only (the former `QFGeoHA.homCross_of_halves`, unused and now in
`imbrie_attic/_removed_decls/QFGeoHA.lean`, carried the gap as the hypothesis `hclock`). `RestLeaf`'s `Hom` is existential, so the homogeneous set may carry the clock clause.

* `HomGrpC`, `HomCrossStmtC` (FROZEN; they replace `QFGeoHomGrp.HomGrp`, `HomCrossStmt` as the planned `Hom` of
  `RestLeaf` and its leaf). `QFGeoHomGrp` itself was removed as unused in the restructure (2026-12-12); it is in
  `imbrie_attic/_removed_decls/QFGeoHomGrp.lean`.
* `homAt_grpC_of_cross`: `HomAt` at `HomGrpC` from the cross statements (what `RestLeaf` and W5 read).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel QPRun QUO2aRun

namespace QFGeoAuditR2
open QPFRowRad QPBXTCCertP QPBXTCCert QPT2Cat QPBXTC QRM12N

section Grp
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (sp : ℕ → ℝ)

/-- **The births homogeneous for the group of `v`, clocked (FROZEN)**: nested in the birth box, and in the
sample box, of the own core `bw` of some row `w` of `v`'s Hölder group, and born before the clock of `w`. -/
def HomGrpC (G : DRGeoP) {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class} {C : I1BRun.Consts} {dstar : ℝ}
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (kb : Bix) : Prop :=
  ∃ (w : Fin c.rows.length) (bw : PX.FH.BirthRec), P.d.group w = P.d.group v ∧ CoreOwnAtP G P w bw ∧
    HomOwn F γ L e (.core bw) (QPFRow.bixRec kb) ∧ kb.1 < (c.rows.get w).t

/-- **Cross homogeneity, clocked (FROZEN, not proved)**: `QFGeoHomGrp.HomCrossStmt` at the births born before
the clock of `w`. -/
def HomCrossStmtC (G : DRGeoP) {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class} {C : I1BRun.Consts} {dstar : ℝ}
    (P : Plan T F γ L e n c C dstar) (v w : Fin c.rows.length) (bw : PX.FH.BirthRec) : Prop :=
  P.d.group w = P.d.group v → CoreOwnAtP G P w bw →
    HomAt (rowC T F γ sp L e c (c.rows.get v))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (fun kb => HomOwn F γ L e (.core bw) (QPFRow.bixRec kb) ∧ kb.1 < (c.rows.get w).t)

variable {T F γ sp}

/-- **`HomAt` at the clocked group set** from the clocked cross statements. -/
theorem homAt_grpC_of_cross {G : DRGeoP} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class} {C : I1BRun.Consts}
    {dstar : ℝ} (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length)
    (h : ∀ w bw, HomCrossStmtC T F γ sp G P v w bw) :
    HomAt (rowC T F γ sp L e c (c.rows.get v))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) (HomGrpC T F γ G P v) := by
  intro x y hxy b hb hH
  obtain ⟨w, bw, hg, hc, hHo, hk⟩ := hH
  exact h w bw hg hc x y hxy b hb ⟨hHo, hk⟩

end Grp

end QFGeoAuditR2
