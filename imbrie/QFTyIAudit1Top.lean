import imbrie.QFTyIOp
import imbrie.QFTyIOpF
import imbrie.QFTyIWitLeaf

/-! # QFTyIAudit1Top · lead audit, round 1: the Type I input from the leaves left after round 1

QA workflow, Type I input, lead. Log: `imbrie/QF_TYI_log_r1.md`. New file.

`QR3P.Gen.qaStatement_3Q_topKP` reads `typeI : (QRSM.TypeISrcg QRPC.ConstRec.new) P` (field of
`QR3P.Gen.TopInputsGP`). Route `RowsSrcg` (lead decision, `QF_TYI_log.md` §2).

* `typeISrcg_of_three`: `QFTyITop.typeISrcg_of_leaves` with the leaf `WitAgreeLeaf` discharged by W1
  (`QFTyIWitLeaf.witAgreeLeaf`). Leaves: `QRD4S.OpInWg`, `QFTyITop.OpInFLeaf`, `QFTyITop.RadDLeaf`.
* `typeISrcg_of_strip`: in addition `OpInWg` by W6's `QFTyIOp.opInWg_of_ptD` and `OpInFLeaf` by W6's
  `QFTyIOpF.opInFLeaf_of_collar`. Leaves: the narrowed collar strip `QRCSP.CollarStripPtD` (t2s lead's target) at every
  `γ` in range, `QFTyIOp.WitTestsg` (CIRCULAR as a whole statement: an output of the T1 chain that `OpInWg` feeds;
  needs a per-clock restatement and a joint clock induction before it can be closed), `QFTyIOp.Clock0Degg` and
  `QFTyIOpF.Clock0DegFg` (clock 0 at degenerate keys `¬ lo e + 1 ≤ hi e`), `QFTyIOpF.CollarOpInFg` (the collar part
  of the formal-run clause: no statement in the tree), `QFTyITop.RadDLeaf`.
* `*_new` at `ConstRec.new`. The two consumer-check `example`s (both fill the field `typeI` of
  `QR3P.Gen.TopInputsGP`) were removed as unused (now in the attic). -/

set_option autoImplicit false

noncomputable section

namespace QFTyIAudit1Top

open ImbrieModel

/-- **`TypeISrcg` from three leaves** (`WitAgreeLeaf` discharged, W1). -/
theorem typeISrcg_of_three {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)
    (hop : QRD4S.OpInWg Crec P) (hopF : QFTyITop.OpInFLeaf Crec P) (hrad : QFTyITop.RadDLeaf Crec P) :
    QRSM.TypeISrcg Crec P :=
  QFTyITop.typeISrcg_of_leaves P hop hopF (QFTyIWitLeaf.witAgreeLeaf Crec P) hrad

/-- **`TypeISrcg` from the strip and the named residuals of W6** (with W1). -/
theorem typeISrcg_of_strip {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)
    (hs : ∀ γ, (QXFinal3.F3g Crec P QUConst.qStar).InRange γ →
      QRCSP.CollarStripPtD Crec P QUConst.qStar QUConst.qStar.par1 γ)
    (ht : QFTyIOp.WitTestsg Crec P) (h0 : QFTyIOp.Clock0Degg Crec P)
    (hc : QFTyIOpF.CollarOpInFg Crec P) (h0F : QFTyIOpF.Clock0DegFg Crec P)
    (hrad : QFTyITop.RadDLeaf Crec P) : QRSM.TypeISrcg Crec P :=
  typeISrcg_of_three P (QFTyIOp.opInWg_of_ptD hs ht h0) (QFTyIOpF.opInFLeaf_of_collar hc h0F) hrad

/-- `typeISrcg_of_three` at the top's constant record. -/
theorem typeISrcg_new_of_three (P : DisorderLaw) (hop : QRD4S.OpInWg QRPC.ConstRec.new P)
    (hopF : QFTyITop.OpInFLeaf QRPC.ConstRec.new P) (hrad : QFTyITop.RadDLeaf QRPC.ConstRec.new P) :
    QRSM.TypeISrcg QRPC.ConstRec.new P :=
  typeISrcg_of_three P hop hopF hrad

/-- `typeISrcg_of_strip` at the top's constant record. -/
theorem typeISrcg_new_of_strip (P : DisorderLaw)
    (hs : ∀ γ, (QXFinal3.F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QRCSP.CollarStripPtD QRPC.ConstRec.new P QUConst.qStar QUConst.qStar.par1 γ)
    (ht : QFTyIOp.WitTestsg QRPC.ConstRec.new P) (h0 : QFTyIOp.Clock0Degg QRPC.ConstRec.new P)
    (hc : QFTyIOpF.CollarOpInFg QRPC.ConstRec.new P) (h0F : QFTyIOpF.Clock0DegFg QRPC.ConstRec.new P)
    (hrad : QFTyITop.RadDLeaf QRPC.ConstRec.new P) : QRSM.TypeISrcg QRPC.ConstRec.new P :=
  typeISrcg_of_strip P hs ht h0 hc h0F hrad

end QFTyIAudit1Top
