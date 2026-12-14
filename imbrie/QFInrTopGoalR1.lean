import imbrie.QFInrMin
import imbrie.QFClsW9C
import imbrie.QFTyIAudit1Top
import imbrie.QPBXTCLinkF3
import imbrie.QPT2CatCode
import imbrie.QXFinal3

/-! # QFInrTopGoalR1 · the common target, re-issued after `2830c2d` (cls and typeI round 1 pushed)

QA workflow 2026-12-10, inert lead (final assembly), round 1. Log: `imbrie/QF_INR_log.md` §4.
New file; nothing existing edited. Supersedes `QFInrTopGoal` (the snapshot at b4eb92f) for `cls` and `typeI`:

| input | reduction used (pushed) | open leaves (hypotheses here) |
|---|---|---|
| encoder | none (Pablo's track) | `ha hj hl hr hops window` (verbatim from `qaStatement_3Q_topKP`) |
| `cls` | `QFClsW9C.cls_field_of_cover` | `TailCoverLeaf` (`QFClsW9.TailCover15` at `zsQ₀`; implied by the old `TailBridgeStmt`) |
| `inert` | none at `ι`; discharged at `⊤` (`QFInrTop`) and at `ιY` (`QFInrMin`) | `InertLeaf ι` (generic form only) |
| `geo` | as in `QFInrTopGoal.geo_of_leaves` | `CollarPtLeaf`, `ZoneJ5Leaf ι`, `GuardAsgLeaf ι`, `RestLeafs ι sp` |
| `t2s` | as in `QFInrTopGoal.t2s_of_strip` | `StripLeaf` |
| `typeI` | `QFTyIAudit1Top.typeISrcg_new_of_three` (`rows_late` proved inside) | `OpInWgLeaf`, `OpInFLeaf`, `RadDLeaf` |

Fork (`QRGF.qaStatement_3Q_topKPF`): `cls`, `inert`, `typeI` as above; `GeoFLeaf ι`, `MeasRowLeaf`, `ClsStripLeaf`.

Known status of the geo/t2s leaves at this point (the geo and t2s leads' round-1 work is not pushed yet):
`ZoneJ5Leaf` is false as frozen for arbitrary states (`QR_HLF2_log.md` §2; re-freeze at `GapQ` in `QFGeoFrz`). A finer
typeI split exists (`QFTyIAudit1Top.typeISrcg_new_of_strip`: `CollarStripPtD`, `WitTestsg`, `Clock0Degg`,
`CollarOpInFg`, `Clock0DegFg`, `RadDLeaf`); it is not used here because `WitTestsg` is circular as one statement
(roadmap 2.0j).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel QPT2Cat QPBXTC
open QPBXTCLink QXFinal3
open QRGeoKP

namespace QFInrTopGoalR1

/-! ## 1. The new leaves -/

section Leaves
variable (P : DisorderLaw)

/-- **cls / W9 (round 1)**: the weaker tail cover with coefficient 15 at `zsQ₀`. -/
abbrev TailCoverLeaf : Prop :=
  ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
    QFClsW9.TailCover15 (F3g QRPC.ConstRec.new P QUConst.qStar) γ
      (cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3)) (QRL6V2.zsQ₀ QRPC.ConstRec.new P γ)

/-- **typeI / `opIn`** (the frozen `QRD4S.OpInWg`). -/
abbrev OpInWgLeaf : Prop := QRD4S.OpInWg QRPC.ConstRec.new P

/-- **typeI / `opInF`** (the field of `RowsSrcg`). -/
abbrev OpInFLeaf : Prop := QFTyITop.OpInFLeaf QRPC.ConstRec.new P

/-- **typeI / `radD`** on `D*`. -/
abbrev RadDLeaf : Prop := QFTyITop.RadDLeaf QRPC.ConstRec.new P

end Leaves

/-! ## 2. Route C -/

/-- **The common target, route C, round 1**: `QAStatement P` from the six encoder bounds and the open leaves of
`cls` (`TailCover15`), `inert` (at `ι`), `geo` (four leaves), `t2s` (class strip) and `typeI` (three leaves). -/
theorem qaStatement_of_leavesR1 (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) (sp : ℕ → ℝ)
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
    (hCollar : QFInrTopGoal.CollarPtLeaf P) (hZoneJ5 : QFInrTopGoal.ZoneJ5Leaf P ι)
    (hGuardAsg : QFInrTopGoal.GuardAsgLeaf P ι) (hRest : QFInrTopGoal.RestLeafs P ι sp)
    (hStrip : QFInrTopGoal.StripLeaf P)
    (hOp : OpInWgLeaf P) (hOpF : OpInFLeaf P) (hRad : RadDLeaf P) :
    ImbrieModel.QAStatement P :=
  QR3P.Gen.qaStatement_3Q_topKP P ι hK ha hj hl hr hops window
    ⟨QFClsW9C.cls_field_of_cover P ι hTail, hInert,
      QFInrTopGoal.geo_of_leaves sp hCollar hZoneJ5 hGuardAsg hRest, QFInrTopGoal.t2s_of_strip hStrip,
      QFTyIAudit1Top.typeISrcg_new_of_three P hOp hOpF hRad⟩

/-- **Round 1, route C, at `ι = ⊤`**: no inert hypothesis. -/
theorem qaStatement_of_leavesR1_top (P : DisorderLaw) (sp : ℕ → ℝ)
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
    (hCollar : QFInrTopGoal.CollarPtLeaf P) (hZoneJ5 : QFInrTopGoal.ZoneJ5Leaf P (fun _ => QRCI.iTop))
    (hGuardAsg : QFInrTopGoal.GuardAsgLeaf P (fun _ => QRCI.iTop))
    (hRest : QFInrTopGoal.RestLeafs P (fun _ => QRCI.iTop) sp)
    (hStrip : QFInrTopGoal.StripLeaf P)
    (hOp : OpInWgLeaf P) (hOpF : OpInFLeaf P) (hRad : RadDLeaf P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_leavesR1 P (fun _ => QRCI.iTop) sp hK ha hj hl hr hops window hTail
    (fun γ _ => QFInrTop.inertSelWg_geoIP_top (Crec := QRPC.ConstRec.new) P γ) hCollar hZoneJ5 hGuardAsg hRest
    hStrip hOp hOpF hRad

/-- **Round 1, route C, at `ιY`** (the least inert predicate; geo leaves implied by those at `⊤`). -/
theorem qaStatement_of_leavesR1_iY (P : DisorderLaw) (sp : ℕ → ℝ)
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
    (hZoneJ5 : QFInrTopGoal.ZoneJ5Leaf P (QFInrMin.iY QRPC.ConstRec.new P))
    (hGuardAsg : QFInrTopGoal.GuardAsgLeaf P (QFInrMin.iY QRPC.ConstRec.new P))
    (hRest : QFInrTopGoal.RestLeafs P (QFInrMin.iY QRPC.ConstRec.new P) sp)
    (hStrip : QFInrTopGoal.StripLeaf P)
    (hOp : OpInWgLeaf P) (hOpF : OpInFLeaf P) (hRad : RadDLeaf P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_leavesR1 P (QFInrMin.iY QRPC.ConstRec.new P) sp hK ha hj hl hr hops window hTail
    (fun γ _ => QFInrMin.inertSelWg_iY QRPC.ConstRec.new P γ) hCollar hZoneJ5 hGuardAsg hRest hStrip hOp hOpF hRad

/-! ## 3. The fork -/

/-- **The common target on the fork, round 1.** -/
theorem qaStatement_of_leavesFR1 (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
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
    (hGeoF : QFInrTopGoal.GeoFLeaf P ι) (hMeas : QFInrTopGoal.MeasRowLeaf P)
    (hStripF : QFInrTopGoal.ClsStripLeaf P)
    (hOp : OpInWgLeaf P) (hOpF : OpInFLeaf P) (hRad : RadDLeaf P) :
    ImbrieModel.QAStatement P :=
  QRGF.qaStatement_3Q_topKPF P ι hK ha hj hl hr hops window
    ⟨QFClsW9C.cls_field_of_cover P ι hTail, hInert, hGeoF, hMeas, hStripF,
      QFTyIAudit1Top.typeISrcg_new_of_three P hOp hOpF hRad⟩

/-- **Round 1, fork, at `ι = ⊤`.** -/
theorem qaStatement_of_leavesFR1_top (P : DisorderLaw)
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
    (hGeoF : QFInrTopGoal.GeoFLeaf P (fun _ => QRCI.iTop)) (hMeas : QFInrTopGoal.MeasRowLeaf P)
    (hStripF : QFInrTopGoal.ClsStripLeaf P)
    (hOp : OpInWgLeaf P) (hOpF : OpInFLeaf P) (hRad : RadDLeaf P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_leavesFR1 P (fun _ => QRCI.iTop) hK ha hj hl hr hops window hTail
    (fun γ _ => QFInrTop.inertSelWg_geoIP_top (Crec := QRPC.ConstRec.new) P γ) hGeoF hMeas hStripF hOp hOpF hRad

/-- **Round 1, fork, at `ιY`.** -/
theorem qaStatement_of_leavesFR1_iY (P : DisorderLaw)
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
    (hGeoF : QFInrTopGoal.GeoFLeaf P (QFInrMin.iY QRPC.ConstRec.new P)) (hMeas : QFInrTopGoal.MeasRowLeaf P)
    (hStripF : QFInrTopGoal.ClsStripLeaf P)
    (hOp : OpInWgLeaf P) (hOpF : OpInFLeaf P) (hRad : RadDLeaf P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_leavesFR1 P (QFInrMin.iY QRPC.ConstRec.new P) hK ha hj hl hr hops window hTail
    (fun γ _ => QFInrMin.inertSelWg_iY QRPC.ConstRec.new P γ) hGeoF hMeas hStripF hOp hOpF hRad

end QFInrTopGoalR1
