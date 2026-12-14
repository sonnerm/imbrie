import imbrie.QFInrSepII
import imbrie.QFInrTopGoalR1
import imbrie.QFInrTopGoalR2
import imbrie.QPBXTCLinkF3
import imbrie.QPSpineSel
import imbrie.QPT2CatCode
import imbrie.QRGeoKP
import imbrie.QXFinal3

/-! # QFInrTopGoalR2S · the common target with (SEP) as a named leaf

QA workflow 2026-12-10, inert lead (final assembly), round 2. Log: `imbrie/QF_INR_log_r2.md` §9.
New file; nothing existing edited.

The geo leaf `RestLeafs` (`QRM12N.RestRec`, W4–W7) is split by the frozen (SEP) statement
`QFInrSepII.SepRec` into
* `SepLeafs` (inert lead): ring births (birth box not inside `Qu e`) are invisible to the read of every kept row;
* `RestRingLeafs` (geo lead): `RestRec` with W5 `SensOff` and W6 `FrozenGR` in ring-frozen form
  (`QFInrSepII.RestRecRing`); W4 and W7 verbatim.
`restLeafs_of_sep` (pointwise `QFInrSepII.restRec_of_ring`), `restRingLeafs_of` (the converse, so nothing is lost),
and the common target in this form: `qaStatement_of_leavesR2S` (any `ι`) and `qaStatement_of_leavesR2S_top`
(`ι = ⊤`, no inert hypothesis). Its hypotheses: the six encoder bounds, `TailCover15` (cls), `CollarStripPt`,
`SepLeafs`, `RestRingLeafs` (geo, with (SEP) from inert), the class strip (t2s), and typeI's three leaves.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel QPT2Cat
open QPBXTCLink QPSpine QXFinal3
open QRGeoKP

namespace QFInrTopGoalR2S
open QFInrTopGoalR1

section Leaves
variable (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) (sp : ℕ → ℝ)

/-- **inert / (SEP)** at every record class (`QFInrSepII.SepRec`), at the parameters of `RestLeafs`. -/
abbrev SepLeafs : Prop :=
  ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
    QFInrSepII.SepRec (Crec := QRPC.ConstRec.new) P QUConst.qStar γ
      (cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3))
      (geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ)) (QUFin.Csg QRPC.ConstRec.new hγ) 2 sp

/-- **geo / W4–W7 with W5, W6 ring-frozen** (`QFInrSepII.RestRecRing`), at the parameters of `RestLeafs`. -/
abbrev RestRingLeafs : Prop :=
  ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
    QFInrSepII.RestRecRing (Crec := QRPC.ConstRec.new) P QUConst.qStar γ
      (cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3))
      (geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ)) (QUFin.Csg QRPC.ConstRec.new hγ) 2
      (ledSpg QRPC.ConstRec.new P γ) sp

/-- **`RestLeafs` from (SEP) and the ring-frozen leaves.** -/
theorem restLeafs_of_sep (hS : SepLeafs P ι sp) (hR : RestRingLeafs P ι sp) :
    QFInrTopGoal.RestLeafs P ι sp :=
  fun γ hγ => QFInrSepII.restRec_of_ring _ _ _ _ _ _ _ _ _ (hS γ hγ) (hR γ hγ)

/-- **The converse**: under (SEP), `RestLeafs` gives the ring-frozen leaves. -/
theorem restRingLeafs_of (hS : SepLeafs P ι sp) (hR : QFInrTopGoal.RestLeafs P ι sp) :
    RestRingLeafs P ι sp :=
  fun γ hγ => QFInrSepII.restRecRing_of _ _ _ _ _ _ _ _ _ (hS γ hγ) (hR γ hγ)

end Leaves

/-- **The common target with (SEP) named, route C, any `ι`.** -/
theorem qaStatement_of_leavesR2S (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) (sp : ℕ → ℝ)
    {Ka Kj Kl Kr : ℕ} (hK : Ka + Kj + Kl + Kr ≤ 122716)
    (ha : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.AncBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) Ka)
    (hj : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.JmpBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) Kj)
    (hl : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.LeafBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) Kl)
    (hr : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.RotBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) Kr)
    (hops : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.OpsBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) 20000)
    (window : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.LabelBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) 35000)
    (hTail : TailCoverLeaf P)
    (hInert : QFInrTopGoal.InertLeaf P ι)
    (hCollar : QFInrTopGoal.CollarPtLeaf P)
    (hSep : SepLeafs P ι sp) (hRestR : RestRingLeafs P ι sp)
    (hStrip : QFInrTopGoal.StripLeaf P)
    (hOp : OpInWgLeaf P) (hOpF : OpInFLeaf P) (hRad : RadDLeaf P) :
    ImbrieModel.QAStatement P :=
  QFInrTopGoalR2.qaStatement_of_leavesR2 P ι sp hK ha hj hl hr hops window hTail hInert hCollar
    (restLeafs_of_sep P ι sp hSep hRestR) hStrip hOp hOpF hRad

/-- **The common target with (SEP) named, route C, at `ι = ⊤`** (no inert hypothesis). -/
theorem qaStatement_of_leavesR2S_top (P : DisorderLaw) (sp : ℕ → ℝ)
    {Ka Kj Kl Kr : ℕ} (hK : Ka + Kj + Kl + Kr ≤ 122716)
    (ha : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.AncBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) Ka)
    (hj : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.JmpBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) Kj)
    (hl : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.LeafBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) Kl)
    (hr : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.RotBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) Kr)
    (hops : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.OpsBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) 20000)
    (window : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.LabelBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) 35000)
    (hTail : TailCoverLeaf P)
    (hCollar : QFInrTopGoal.CollarPtLeaf P)
    (hSep : SepLeafs P (fun _ => QRCI.iTop) sp) (hRestR : RestRingLeafs P (fun _ => QRCI.iTop) sp)
    (hStrip : QFInrTopGoal.StripLeaf P)
    (hOp : OpInWgLeaf P) (hOpF : OpInFLeaf P) (hRad : RadDLeaf P) :
    ImbrieModel.QAStatement P :=
  QFInrTopGoalR2.qaStatement_of_leavesR2_top P sp hK ha hj hl hr hops window hTail hCollar
    (restLeafs_of_sep P _ sp hSep hRestR) hStrip hOp hOpF hRad

end QFInrTopGoalR2S
