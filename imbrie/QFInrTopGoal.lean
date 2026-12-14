import imbrie.QFInrTop
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCLinkF3
import imbrie.QPSpineSel
import imbrie.QPT2CatCode
import imbrie.QRCLFB
import imbrie.QRGLSclAll
import imbrie.QRGeoKP
import imbrie.QRLEFactsTopZ
import imbrie.QRM7W9R
import imbrie.QRTagSumKP
import imbrie.QXFinal3

/-! # QFInrTopGoal · the common target: `QAStatement P` from the open leaves of the five inputs

QA workflow 2026-12-10, inert lead (final assembly), round 1. Log: `imbrie/QF_INR_log.md` §4.
New file; nothing existing edited.

Each open leaf is ONE named hypothesis; everything proved on the route is discharged inside the proof.
State of the reductions used (commits on `bounded-mbl-rg` up to `b4eb92f`):

| input | reduction used | open leaves (hypotheses here) |
|---|---|---|
| encoder | none (Pablo's track) | `ha hj hl hr hops window` (verbatim from `qaStatement_3Q_topKP`) |
| `cls` | `QRTagSum.clsSlotsg_KP_of_budgets` + `QRM7.rootIvStmt_F3g` + `21 ≤ 5282` | `TailLeaf` (W9 `TailBridgeStmt`) |
| `inert` | none (route generic in `ι`); at `ι = ⊤` `QFInrTop.inertSelWg_geoIP_top` | `InertLeaf ι` (absent at `⊤`) |
| `geo` | `QRGLScl.geoOpenRg_F3g_loc` (RunScl proved) + `QRLE.allRec_birthLocOwnR_F3g'` (`legal_F3g`, `ϑ` by `rfl`) | `CollarPtLeaf`, `ZoneJ5Leaf ι`, `GuardAsgLeaf ι`, `RestLeafs ι sp` |
| `t2s` | `QRCLF.t2s_stripg` (collar `clsCollar0_F3g`, EdgeReads `clsEdgeReadsLowB_F3g` proved) | `StripLeaf` (`ClsStripG … flId`) |
| `typeI` | none | `TypeILeaf` (`QRSM.TypeISrcg`) |

Fork (`QRGF.qaStatement_3Q_topKPF`): `cls`, `inert`, `typeI` as above; `GeoFLeaf ι` (`GeoOpenRgF … zeroClsF`, no
reduction yet), `MeasRowLeaf` (Borel rows of `semF zeroClsF`), `ClsStripLeaf` (`QRCL.ClsStrip`).

`sp` (the per-clock spread of the cone demotion `QRM12N.rowC`) and `ι` are free parameters: the theorems hold for
every choice. The `_top` corollaries fix `ι = fun _ => QRCI.iTop` and drop `InertLeaf`; `QFInrMin` gives the same
at the least predicate `ιY` (geo leaves at `ιY` are implied by those at `⊤`).

Status of the leaves at this snapshot (lead's audit, round 1; `QF_INR_log.md` §4):
* `ZoneJ5Leaf`: `HLFZoneJ5PassStmt` is FALSE at definition level for arbitrary states (`QR_HLF2_log.md` §2); the geo
  lead's re-freeze is `QFGeoFrz` (restricted to gap-tested disorders `GapQ`).
* `TailLeaf`: `TailBridgeStmt` is very likely false at crowded principals (handoff 2026-12-09T2145Z,
  `QR_M7_W9B_log.md`); the cls lead is re-freezing it.
* `StripLeaf`/`ClsStripLeaf`: known refinements end in open leaves only (core + pad parts, pads from
  `CDRelAtomCls` + `ExtCls`, the former `QRCSDShape.clsStripG_of_parts`, now in the attic; `QRCLSG.clsStripG_of_cellCoverg`), so the strip is kept whole.
* The target is re-issued as a new file each round with the other leads' audited re-freezes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel PX QPT2Cat QPBXTCLink QPSpine QPBXTCCertP QXFinal3
open QRGeoKP

namespace QFInrTopGoal

/-! ## 1. The open leaves, one abbreviation each -/

section Leaves
variable (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) (sp : ℕ → ℝ)

/-- **cls / W9**: the tail bridge at `zsQ₀`. -/
abbrev TailLeaf : Prop :=
  ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
    QRM7.TailBridgeStmt (F3g QRPC.ConstRec.new P QUConst.qStar) γ
      (cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3)) (QRL6V2.zsQ₀ QRPC.ConstRec.new P γ)

/-- **inert / M10** at `ι` (discharged at `ι = ⊤`). -/
abbrev InertLeaf : Prop :=
  ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
    (QRYS.InertSelWg QRPC.ConstRec.new) P γ (geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ))

/-- **geo / collar strip at the zone points** (shared with Type I's `CollarStripLeg`). -/
abbrev CollarPtLeaf : Prop :=
  ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
    QRM12ZL.CollarStripPt QRPC.ConstRec.new P QUConst.qStar (T3g QRPC.ConstRec.new P QUConst.qStar).fp γ

/-- **geo / HomLocFacts, ZONE's J5 through the pass** (FROZEN in `QRLEFactsZone`). -/
abbrev ZoneJ5Leaf : Prop :=
  ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
    AllRec (F3g QRPC.ConstRec.new P QUConst.qStar) γ (cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3))
      fun L e n c => QRLE.HLFZoneJ5PassStmt (T3g QRPC.ConstRec.new P QUConst.qStar)
        (F3g QRPC.ConstRec.new P QUConst.qStar) γ (geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ))
        (QUFin.Csg QRPC.ConstRec.new hγ) 2 L e n c

/-- **geo / HomLocFacts, GUARD's one-sample assignment** (FROZEN in `QRLEFactsGuard`). -/
abbrev GuardAsgLeaf : Prop :=
  ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
    AllRec (F3g QRPC.ConstRec.new P QUConst.qStar) γ (cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3))
      fun L e n c => QRLE.HLFGuardAsgStmt (T3g QRPC.ConstRec.new P QUConst.qStar)
        (F3g QRPC.ConstRec.new P QUConst.qStar) γ (geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ))
        (QUFin.Csg QRPC.ConstRec.new hγ) 2 L e n c

/-- **geo / the reduced analytic leaves W4–W7** (`RestRec`: S2Res, RelModGC, FrozenGR, TagCount, with the
homogeneous set from `HomOwnStmt'`), at the cone demotion with spread `sp`. -/
abbrev RestLeafs : Prop :=
  ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
    QRM12N.RestRec (Crec := QRPC.ConstRec.new) P QUConst.qStar γ
      (cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3))
      (geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ)) (QUFin.Csg QRPC.ConstRec.new hγ) 2
      (ledSpg QRPC.ConstRec.new P γ) sp

/-- **t2s / the class strip of the unfiltered run** (identity filter). -/
abbrev StripLeaf : Prop :=
  ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
    QRD3B.ClsStripG (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ 0 4000
      QRD3B.flId

/-- **typeI** (no reduction to named leaves in Lean yet). -/
abbrev TypeILeaf : Prop := (QRSM.TypeISrcg QRPC.ConstRec.new) P

/-- **fork / geo on the ghost-filtered run** (no reduction yet). -/
abbrev GeoFLeaf : Prop :=
  ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
    QRGF.GeoOpenRgF P (geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ)) hγ
      (QPSpine.ledSpg QRPC.ConstRec.new P γ)
      (QPGhE.zeroClsF (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ)

/-- **fork / Borel rows of `semF zeroClsF`.** -/
abbrev MeasRowLeaf : Prop :=
  ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ → ∀ L e c h,
    Measurable ((QPGhE.semF (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ
      (QPGhE.zeroClsF (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ)).row
        L e c h)

/-- **fork / the collar strip at the ghost filter.** -/
abbrev ClsStripLeaf : Prop :=
  ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
    QRCL.ClsStrip (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ 0 4000

end Leaves

/-! ## 2. The discharged fields -/

section Fields
variable {P : DisorderLaw}

/-- `cls` from W9 alone (`RootIvStmt` proved, `TagSumW` proved from the budgets, `B_sh = 5282 ≥ 21`). -/
theorem cls_of_tail (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) (hTail : TailLeaf P) :
    ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QRYC.ClsSlotsg QRPC.ConstRec.new P γ (geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ)) :=
  fun γ hγ => QRTagSum.clsSlotsg_KP_of_budgets (Crec := QRPC.ConstRec.new) P hγ
    (by norm_num [QRPC.ConstRec.new]) (ι γ) (QRM7.rootIvStmt_F3g (Crec := QRPC.ConstRec.new) hγ) (hTail γ hγ)

/-- `geo` from the four geo leaves (`RunScl`, `LegalRunHyp`, ZONE's other parts, GUARDLEFT, GUARDLEN proved). -/
theorem geo_of_leaves {ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop} (sp : ℕ → ℝ) (hCollar : CollarPtLeaf P) (hZ : ZoneJ5Leaf P ι) (hG : GuardAsgLeaf P ι)
    (hR : RestLeafs P ι sp) :
    ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
      (GeoOpenRg QRPC.ConstRec.new) P (geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ)) hγ
        (ledSpg QRPC.ConstRec.new P γ) :=
  fun γ hγ => QRGLScl.geoOpenRg_F3g_loc (Crec := QRPC.ConstRec.new) P (geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ)) hγ
    (ledSpg QRPC.ConstRec.new P γ) sp (hCollar γ hγ)
    (QRLE.allRec_birthLocOwnR_F3g' (Crec := QRPC.ConstRec.new) (T3g QRPC.ConstRec.new P QUConst.qStar)
      (geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ)) (QUFin.Csg QRPC.ConstRec.new hγ) 2 P
      QUConst.qStar (cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3))
      (QUDRFin.legal_F3g (Crec := QRPC.ConstRec.new) P QUConst.qStar hγ) rfl (hZ γ hγ) (hG γ hγ))
    (hR γ hγ)

/-- `t2s` from the class strip at the identity filter. -/
theorem t2s_of_strip (hS : StripLeaf P) :
    ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QULt.ClsStepB (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ 0 4000 :=
  QRCLF.t2s_stripg (Crec := QRPC.ConstRec.new) P QUConst.qStar hS

end Fields

/-! ## 3. The common target (route C) -/

/-- **The common target, route C (`qaStatement_3Q_topKP`)**: `QAStatement P` from the six encoder bounds and the
open leaves of `cls` (W9), `inert` (at `ι`), `geo` (collar point strip, ZONE-J5, GUARD-ASG, `RestRec` at `sp`),
`t2s` (class strip) and `typeI`. -/
theorem qaStatement_of_leaves (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) (sp : ℕ → ℝ)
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
    (hTail : TailLeaf P)
    (hInert : InertLeaf P ι)
    (hCollar : CollarPtLeaf P) (hZoneJ5 : ZoneJ5Leaf P ι) (hGuardAsg : GuardAsgLeaf P ι)
    (hRest : RestLeafs P ι sp)
    (hStrip : StripLeaf P)
    (hTypeI : TypeILeaf P) :
    ImbrieModel.QAStatement P :=
  QR3P.Gen.qaStatement_3Q_topKP P ι hK ha hj hl hr hops window
    ⟨cls_of_tail ι hTail, hInert, geo_of_leaves sp hCollar hZoneJ5 hGuardAsg hRest, t2s_of_strip hStrip, hTypeI⟩

/-- **The common target at `ι = ⊤`** (route C): no inert hypothesis. -/
theorem qaStatement_of_leaves_top (P : DisorderLaw) (sp : ℕ → ℝ)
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
    (hTail : TailLeaf P)
    (hCollar : CollarPtLeaf P) (hZoneJ5 : ZoneJ5Leaf P (fun _ => QRCI.iTop))
    (hGuardAsg : GuardAsgLeaf P (fun _ => QRCI.iTop)) (hRest : RestLeafs P (fun _ => QRCI.iTop) sp)
    (hStrip : StripLeaf P)
    (hTypeI : TypeILeaf P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_leaves P (fun _ => QRCI.iTop) sp hK ha hj hl hr hops window hTail
    (fun γ _ => QFInrTop.inertSelWg_geoIP_top (Crec := QRPC.ConstRec.new) P γ) hCollar hZoneJ5 hGuardAsg hRest hStrip hTypeI

/-! ## 4. The common target on the ghost-free fork -/

/-- **The common target, fork (`QRGF.qaStatement_3Q_topKPF`).** -/
theorem qaStatement_of_leavesF (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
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
    (hTail : TailLeaf P)
    (hInert : InertLeaf P ι)
    (hGeoF : GeoFLeaf P ι) (hMeas : MeasRowLeaf P) (hStripF : ClsStripLeaf P)
    (hTypeI : TypeILeaf P) :
    ImbrieModel.QAStatement P :=
  QRGF.qaStatement_3Q_topKPF P ι hK ha hj hl hr hops window
    ⟨cls_of_tail ι hTail, hInert, hGeoF, hMeas, hStripF, hTypeI⟩

/-- **The common target on the fork at `ι = ⊤`.** -/
theorem qaStatement_of_leavesF_top (P : DisorderLaw)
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
    (hTail : TailLeaf P)
    (hGeoF : GeoFLeaf P (fun _ => QRCI.iTop)) (hMeas : MeasRowLeaf P) (hStripF : ClsStripLeaf P)
    (hTypeI : TypeILeaf P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_leavesF P (fun _ => QRCI.iTop) hK ha hj hl hr hops window hTail
    (fun γ _ => QFInrTop.inertSelWg_geoIP_top (Crec := QRPC.ConstRec.new) P γ) hGeoF hMeas hStripF hTypeI

end QFInrTopGoal
