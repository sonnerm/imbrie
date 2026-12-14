import imbrie.QFTyIDeg
import imbrie.QFTyIPCTop
import imbrie.QFTyIPass
import imbrie.QFTyITest
import imbrie.QFTyIUpTo
import imbrie.QFTyIZone
import imbrie.QXFinal3

/-! # QFTyIAudit2Top · lead audit, round 2: the per-clock reduction with the workers' results plugged in

QA workflow, Type I input, lead. Log: `imbrie/QF_TYI_log_r2.md` §6-§8. New file; nothing existing is edited.

Round 2 froze the per-clock T1 induction (`QFTyIPC`, `QFTyIPCTop.typeISrcg_of_perClock`: nine inputs). The workers
closed four of them and split two:

* `QFTyIZone.zoneLt : ZoneLtStmt` (W-A), `QFTyITest.testsOfPrem : TestsOfPremStmt` (W-B),
  `QFTyIPass.passOut : PassOutStmt` (W-C): closed, statements verbatim the frozen Props;
* `QFTyIUpTo.opLocUpTo_of`, `opFormUpTo_of` (W-D): `OpLocUpTo` from `ZoneLtStmt`, the strip and `Clock0Degg`;
  `OpFormUpTo` from `CollarOpInFLt` and `Clock0DegFg`;
* `QFTyIDeg.clock0Degg_of_eq`, `clock0DegFg_of_eq` (W-E): the degenerate clock-0 clauses from their case
  `hi e = lo e` (`Clock0DegEqg`, `Clock0DegEqFg`); the case `hi e < lo e` is proved.

**`typeISrcg_of_r2`**: `QRSM.TypeISrcg Crec P` from the two per-clock collar leaves (t2s), `Clock0DegEqg`,
`Clock0DegEqFg` and `RadDLeaf`. **Warning (lead, [paper], `QF_TYI_log_r2.md` §7):** `Clock0DegEqg` and
`Clock0DegEqFg` are FALSE (a degenerate key `hi e = lo e` carries a local clock-0 birth whose assigned positive atom
reads `s_{hi e + 1}`, outside the guard), and with them the fields `opIn`, `opInF` of `QRSM.RowsSrcg` and `opInF` of
`QRSM.DRSrcg`; so `TypeISrcg` itself is false and this reduction cannot be closed. It is kept as the record of what
round 2 closed; the replacement route is `QFTyIAudit2Q`.

The former `t1_of_r2` (the T1 pair (`PrinLocT1''`, `GateLocT1`) from the same leaves, the input of
`QFTyIAudit2Q.priceIg_of_t1`) was removed as unused (now in the attic).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QFTyIAudit2Top

open ImbrieModel QXFinal3

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`OpLocUpTo` from the strip and the degenerate case `hi e = lo e`** (W-A's zone form plugged into W-D). -/
theorem opLocUpTo_of_r2 {P : DisorderLaw}
    (hs : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QFTyIPC.CollarStripPtDLt Crec P QUConst.qStar QUConst.qStar.par1 γ)
    (h0 : QFTyIDeg.Clock0DegEqg Crec P) : QFTyIPC.OpLocUpTo Crec P :=
  QFTyIUpTo.opLocUpTo_of (QFTyIZone.zoneLt Crec P) hs (QFTyIDeg.clock0Degg_of_eq h0)

/-- **`OpFormUpTo` from the formal collar clause and the degenerate case `hi e = lo e`.** -/
theorem opFormUpTo_of_r2 {P : DisorderLaw} (hc : QFTyIPC.CollarOpInFLt Crec P)
    (h0F : QFTyIDeg.Clock0DegEqFg Crec P) : QFTyIPC.OpFormUpTo Crec P :=
  QFTyIUpTo.opFormUpTo_of hc (QFTyIDeg.clock0DegFg_of_eq h0F)

/-- **`TypeISrcg` from the round-2 leaves**: `QFTyIPCTop.typeISrcg_of_perClock` with W-A..W-E plugged in.
Leaves: `CollarStripPtDLt` (every `γ`), `CollarOpInFLt` (t2s), `Clock0DegEqg`, `Clock0DegEqFg` (both FALSE
[paper], see the module doc), `RadDLeaf`. -/
theorem typeISrcg_of_r2 {P : DisorderLaw}
    (hs : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QFTyIPC.CollarStripPtDLt Crec P QUConst.qStar QUConst.qStar.par1 γ)
    (hc : QFTyIPC.CollarOpInFLt Crec P) (h0 : QFTyIDeg.Clock0DegEqg Crec P)
    (h0F : QFTyIDeg.Clock0DegEqFg Crec P) (hrad : QFTyITop.RadDLeaf Crec P) : QRSM.TypeISrcg Crec P :=
  QFTyIPCTop.typeISrcg_of_perClock hs hc (QFTyIDeg.clock0Degg_of_eq h0) (QFTyIDeg.clock0DegFg_of_eq h0F)
    (QFTyITest.testsOfPrem P) (opLocUpTo_of_r2 hs h0) (opFormUpTo_of_r2 hc h0F) (QFTyIPass.passOut P) hrad

/-- `typeISrcg_of_r2` at the top's constant record. -/
theorem typeISrcg_new_of_r2 (P : DisorderLaw)
    (hs : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QFTyIPC.CollarStripPtDLt QRPC.ConstRec.new P QUConst.qStar QUConst.qStar.par1 γ)
    (hc : QFTyIPC.CollarOpInFLt QRPC.ConstRec.new P) (h0 : QFTyIDeg.Clock0DegEqg QRPC.ConstRec.new P)
    (h0F : QFTyIDeg.Clock0DegEqFg QRPC.ConstRec.new P) (hrad : QFTyITop.RadDLeaf QRPC.ConstRec.new P) :
    QRSM.TypeISrcg QRPC.ConstRec.new P :=
  typeISrcg_of_r2 hs hc h0 h0F hrad

end QFTyIAudit2Top
