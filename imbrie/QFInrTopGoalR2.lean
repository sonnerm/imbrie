import imbrie.QFGeoAuditR1Top
import imbrie.QFGeoMeas
import imbrie.QFInrTopGoalR1
import imbrie.QPSpineSel
import imbrie.QPT2CatCode
import imbrie.QRGeoKP
import imbrie.QXFinal3

/-! # QFInrTopGoalR2 · the common target, re-issued after the geo lead's round-1 compositions

QA workflow 2026-12-10, inert lead (final assembly), round 2. Log: `imbrie/QF_INR_log_r2.md` §1.
New file; nothing existing edited. Supersedes `QFInrTopGoalR1` for `geo` and for the fork's `measRow`:

| input | reduction used | open leaves (hypotheses here) |
|---|---|---|
| encoder | none (Pablo's track) | `ha hj hl hr hops window` (verbatim from `qaStatement_3Q_topKP`) |
| `cls` | `QFClsW9C.cls_field_of_cover` (pushed, 2830c2d) | `TailCoverLeaf` |
| `inert` | none at `ι`; discharged at `⊤` and at `ιY` (pushed, c3f470d) | `InertLeaf ι` (generic form only) |
| `geo` | `QFGeoAuditR1Top.geoField_of_t2s` (geo round 1, pushed in 2c3f33d) | `CollarPtLeaf`, `RestLeafs ι sp` |
| `t2s` | `QFInrTopGoal.t2s_of_strip` | `StripLeaf` |
| `typeI` | `QFTyIAudit1Top.typeISrcg_new_of_three` (pushed) | `OpInWgLeaf`, `OpInFLeaf`, `RadDLeaf` |

What changed against R1: the geo leaves `ZoneJ5Leaf` (false as frozen for arbitrary states) and `GuardAsgLeaf` are
gone. The geo lead re-froze ZONE-J5 at gap-tested disorders (`QFGeoFrz.GapQ`), proved the gate half
(`QFGeoGOneTop`) and the operator half (`QFGeoJ5OpTop`), and reduced `HLFGuardAsgStmt` to the class step
`QULt.ClsStepB … 0 4000`, which is the `t2s` field and is produced here from `StripLeaf`. So the geo field needs
only `CollarStripPt`, the `t2s` field and `RestRec`.

Fork (`QRGF.qaStatement_3Q_topKPF`): `cls`, `inert`, `typeI` as above; `GeoFLeaf ι`, `ClsStripLeaf`. The field
`measRow` is discharged by `QFGeoMeas.measRow_F3g` (geo round 1, pushed in 2c3f33d).

Dependency note: this file imports the geo round-1 files `QFGeoAuditR1Top` and `QFGeoMeas`, pushed in 2c3f33d.
(SEP) as a named leaf (`RestLeafs` split into `SepLeafs` and `RestRingLeafs`): `QFInrTopGoalR2S`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel QPT2Cat
open QPSpine QXFinal3
open QRGeoKP

namespace QFInrTopGoalR2

open QFInrTopGoalR1

/-! ## 1. The discharged fields -/

section Fields
variable {P : DisorderLaw}

/-- **The `geo` field** from `CollarPtLeaf`, `StripLeaf` (through the `t2s` field) and `RestLeafs` only. -/
theorem geo_of_rest {ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop} (sp : ℕ → ℝ)
    (hCollar : QFInrTopGoal.CollarPtLeaf P) (hStrip : QFInrTopGoal.StripLeaf P)
    (hRest : QFInrTopGoal.RestLeafs P ι sp) :
    ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
      (GeoOpenRg QRPC.ConstRec.new) P (geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ)) hγ
        (ledSpg QRPC.ConstRec.new P γ) :=
  QFGeoAuditR1Top.geoField_of_t2s (Crec := QRPC.ConstRec.new) P ι sp hCollar
    (QFInrTopGoal.t2s_of_strip hStrip) hRest

/-- **The fork's `measRow` field**, proved (geo round 1). -/
theorem measRow_new (P : DisorderLaw) : QFInrTopGoal.MeasRowLeaf P :=
  QFGeoMeas.measRow_F3g (Crec := QRPC.ConstRec.new) P

end Fields

/-! ## 2. Route C -/

/-- **The common target, route C, round 2**: `QAStatement P` from the six encoder bounds and the open leaves of
`cls` (`TailCover15`), `inert` (at `ι`), `geo` (`CollarStripPt`, `RestRec`), `t2s` (class strip) and `typeI`
(three leaves). -/
theorem qaStatement_of_leavesR2 (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) (sp : ℕ → ℝ)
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
    (hCollar : QFInrTopGoal.CollarPtLeaf P) (hRest : QFInrTopGoal.RestLeafs P ι sp)
    (hStrip : QFInrTopGoal.StripLeaf P)
    (hOp : OpInWgLeaf P) (hOpF : OpInFLeaf P) (hRad : RadDLeaf P) :
    ImbrieModel.QAStatement P :=
  QR3P.Gen.qaStatement_3Q_topKP P ι hK ha hj hl hr hops window
    ⟨QFClsW9C.cls_field_of_cover P ι hTail, hInert, geo_of_rest sp hCollar hStrip hRest,
      QFInrTopGoal.t2s_of_strip hStrip, QFTyIAudit1Top.typeISrcg_new_of_three P hOp hOpF hRad⟩

/-- **Round 2, route C, at `ι = ⊤`** (no inert hypothesis): the current common target. -/
theorem qaStatement_of_leavesR2_top (P : DisorderLaw) (sp : ℕ → ℝ)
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
    (hRest : QFInrTopGoal.RestLeafs P (fun _ => QRCI.iTop) sp)
    (hStrip : QFInrTopGoal.StripLeaf P)
    (hOp : OpInWgLeaf P) (hOpF : OpInFLeaf P) (hRad : RadDLeaf P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_leavesR2 P (fun _ => QRCI.iTop) sp hK ha hj hl hr hops window hTail
    (fun γ _ => QFInrTop.inertSelWg_geoIP_top (Crec := QRPC.ConstRec.new) P γ) hCollar hRest hStrip hOp hOpF hRad

/-- **Round 2, route C, at `ιY`** (the least inert predicate). -/
theorem qaStatement_of_leavesR2_iY (P : DisorderLaw) (sp : ℕ → ℝ)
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
    (hRest : QFInrTopGoal.RestLeafs P (QFInrMin.iY QRPC.ConstRec.new P) sp)
    (hStrip : QFInrTopGoal.StripLeaf P)
    (hOp : OpInWgLeaf P) (hOpF : OpInFLeaf P) (hRad : RadDLeaf P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_leavesR2 P (QFInrMin.iY QRPC.ConstRec.new P) sp hK ha hj hl hr hops window hTail
    (fun γ _ => QFInrMin.inertSelWg_iY QRPC.ConstRec.new P γ) hCollar hRest hStrip hOp hOpF hRad

/-- **Consumer check**: the hypotheses at `⊤` suffice for the target at `ιY` (`RestRec` is antitone in `ι`). -/
theorem qaStatement_of_leavesR2_iY_of_top (P : DisorderLaw) (sp : ℕ → ℝ)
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
    (hRest : QFInrTopGoal.RestLeafs P (fun _ => QRCI.iTop) sp)
    (hStrip : QFInrTopGoal.StripLeaf P)
    (hOp : OpInWgLeaf P) (hOpF : OpInFLeaf P) (hRad : RadDLeaf P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_leavesR2_iY P sp hK ha hj hl hr hops window hTail hCollar
    (QFInrMin.restLeafs_anti _ sp hRest) hStrip hOp hOpF hRad

/-! ## 3. The fork -/

/-- **The common target on the fork, round 2** (`measRow` discharged). -/
theorem qaStatement_of_leavesFR2 (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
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
    (hGeoF : QFInrTopGoal.GeoFLeaf P ι) (hStripF : QFInrTopGoal.ClsStripLeaf P)
    (hOp : OpInWgLeaf P) (hOpF : OpInFLeaf P) (hRad : RadDLeaf P) :
    ImbrieModel.QAStatement P :=
  QRGF.qaStatement_3Q_topKPF P ι hK ha hj hl hr hops window
    ⟨QFClsW9C.cls_field_of_cover P ι hTail, hInert, hGeoF, measRow_new P, hStripF,
      QFTyIAudit1Top.typeISrcg_new_of_three P hOp hOpF hRad⟩

/-- **Round 2, fork, at `ι = ⊤`.** -/
theorem qaStatement_of_leavesFR2_top (P : DisorderLaw)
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
    (hGeoF : QFInrTopGoal.GeoFLeaf P (fun _ => QRCI.iTop)) (hStripF : QFInrTopGoal.ClsStripLeaf P)
    (hOp : OpInWgLeaf P) (hOpF : OpInFLeaf P) (hRad : RadDLeaf P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_leavesFR2 P (fun _ => QRCI.iTop) hK ha hj hl hr hops window hTail
    (fun γ _ => QFInrTop.inertSelWg_geoIP_top (Crec := QRPC.ConstRec.new) P γ) hGeoF hStripF hOp hOpF hRad

/-- **Round 2, fork, at `ιY`.** -/
theorem qaStatement_of_leavesFR2_iY (P : DisorderLaw)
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
    (hGeoF : QFInrTopGoal.GeoFLeaf P (QFInrMin.iY QRPC.ConstRec.new P))
    (hStripF : QFInrTopGoal.ClsStripLeaf P)
    (hOp : OpInWgLeaf P) (hOpF : OpInFLeaf P) (hRad : RadDLeaf P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_leavesFR2 P (QFInrMin.iY QRPC.ConstRec.new P) hK ha hj hl hr hops window hTail
    (fun γ _ => QFInrMin.inertSelWg_iY QRPC.ConstRec.new P γ) hGeoF hStripF hOp hOpF hRad

end QFInrTopGoalR2
