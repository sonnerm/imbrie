import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QRGLHom
import imbrie.QRM12N
import imbrie.QRM12N3

/-! # QRLEHom · D-H1: `HomOwnStmt` re-frozen with the own-core hypothesis

Log: `imbrie/QR_LE_log.md` §1. New file; no existing file edited. Advisor answer 11 (D-H1).

**The check (D-H1).** `QRM12N.RestLeaf … P v o` is consumed only through `QRM12N.frozenDataIIC_of_leaves` and
`QRM12N2.RestRec`, both of which quantify `∀ v o, OwnAt G P v o → RestLeaf … P v o`. The witness `o` is therefore
always an own witness of `v` in the plan: `OwnAt G P v (.core bv)` IS `CoreOwnAtP G P v bv` (definitional,
`QPBXTCCertP.OwnAt`), and `OwnAt G P v (.free s)` is `FreeOwnAt P v s`, where `HomOwn (.free s)` is empty. So the
witness the plan uses for the homogeneous set `Hom = HomOwn o` always satisfies `CoreOwnAtP` when it is a core.

**Re-freeze.** `HomOwnStmt' P v bv := CoreOwnAtP G P v bv → HomOwnStmt P v (.core bv)` (the hypothesis the
statement was missing, `QR_GLHS_log.md` §2.1). The former lemmas `homOwnStmt_ownAt` (from `HomOwnStmt'` at every
core, `HomOwnStmt P v o` at every own witness `o`), `homAt_ownAt` (the `HomAt` statement
`QRM12N.sensOff_of_S2Res` reads for `Hom = HomOwn o`) and `homOwnStmt'_of` (`QRGLHom.homOwnStmt_of` gives
`HomOwnStmt'`) were removed as unused (now in the attic).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel QPRun

namespace QRLE
open QPBXTCCertP QPBXTCCert QPT2Cat QPBXTC QRM12N

section Hom
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (sp : ℕ → ℝ) (G : DRGeoP)

/-- **`HomOwnStmt` re-frozen (FROZEN, not proved)**: at `v`'s own core `bv` (`CoreOwnAtP`), every frozen birth
inside `bbox_bv ∩ QuC e` is homogeneous at the joint pairs of `v`'s group. -/
def HomOwnStmt' {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class} {C : I1BRun.Consts} {dstar : ℝ}
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (bv : PX.FH.BirthRec) : Prop :=
  CoreOwnAtP G P v bv → HomOwnStmt T F γ sp P v (.core bv)

end Hom

end QRLE
