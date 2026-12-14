import imbrie.QFT2sKeyCGeoTop
import imbrie.QFTyIAudit2Q
import imbrie.QFT2sR3Frz
import imbrie.QFInrTopGoalR2S
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QXFinal3

/-! # QFT2sGoal · the common target over `TopInputsGPPr` with every lead's current leaves unpacked

Round 3, t2s lead's worker `t2s-r3-goal`. Log: `QF_T2S_t2s-r3-goal.md`. New file; nothing existing is edited.
Replaces `QFInrTopGoalR1` / `R2` / `R2S` (whose top, `QR3P.Gen.qaStatement_3Q_topKP`, has the false field
`typeI : QRSM.TypeISrcg`). The top is `QFTyIAudit2Q.qaStatement_3Q_topKP_pr` over `QFTyIAudit2Q.TopInputsGPPr`.

This is a WIRING file: no leaf is proved, every leaf is a hypothesis.

| field | reduction used | open leaves |
|---|---|---|
| encoder | none (Pablo's track) | `ha hj hl hr hops window hK` |
| `cls` | `QFClsW9C.cls_field_of_cover` | `TailCoverLeaf P` |
| `inert` | `QFInrTop.inertSelWg_geoIP_top` (at `ι = ⊤`) | none |
| `geo` | `QFT2sKeyCGeoTop.geoField_of_t2s_S` after `collarStripPtS_of_SQ ∘ collarStripPtSQ_of_three`; `RestLeafs` by `QFInrTopGoalR2S.restLeafs_of_sep` | `CoreSK KQ`, `PadBookSK KQ .L`, `PadBookSK KQ .R`, `SepLeafs`, `RestRingLeafs` |
| `t2s` (variant `top`) | `QFT2sAuditR2.t2s_of_three` | `ClsCoreB`, `ClsPadBookB .L`, `ClsPadBookB .R` |
| `t2s` (variant `cmp`) | `QFT2sR3Frz.t2s_of_cmp` | `ClsCoreB`, `ClsPadGeoC/FStmt`, `ClsPadCmpC/F` per side |
| `typeI` | `QFTyIAudit2Q.priceIg_of_t1` | the T1 pair, `RadDLeaf` |
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical

namespace QFT2sGoal

open ImbrieModel QPT2Cat QXFinal3

/-! ## 1. The leaves, named -/

section Leaves
variable (P : DisorderLaw)

/-- **geo / collar strip, core leaf** at the point-strip keys `KQ` (`lo e + 1 ≤ hi e`), at `par' = (T3g …).fp`. -/
abbrev CoreLeafKQ : Prop :=
  ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
    QFT2sAuditR2.CoreSK QRPC.ConstRec.new QFT2sAuditR2.KQ P QUConst.qStar
      (T3g QRPC.ConstRec.new P QUConst.qStar).fp γ

/-- **geo / collar strip, pad comparison of side `s`** at the keys `KQ`. -/
abbrev PadLeafKQ (s : QRCSD.Side) : Prop :=
  ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
    QFT2sAuditR2.PadBookSK QRPC.ConstRec.new QFT2sAuditR2.KQ s P QUConst.qStar
      (T3g QRPC.ConstRec.new P QUConst.qStar).fp γ

/-- **t2s / class core leaf** at `0 4000`. -/
abbrev ClsCoreLeaf : Prop :=
  ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
    QFT2sClsBk.ClsCoreB (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ 0 4000

/-- **t2s / class pad leaf of side `s`** at booking level, `0 4000`. -/
abbrev ClsPadLeaf (s : QRCSD.Side) : Prop :=
  ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
    QFT2sClsBk.ClsPadBookB s (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ
      0 4000

/-- **typeI / the T1 pair** (the hypothesis of `QFTyIAudit2Q.priceIg_of_t1`). -/
abbrev T1PairLeaf : Prop :=
  ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
    QPRLK.PrinLocT1'' (F3g QRPC.ConstRec.new P QUConst.qStar) QUConst.qStar.par1 γ ∧
      QPRLVGate.GateLocT1 (F3g QRPC.ConstRec.new P QUConst.qStar) QUConst.qStar.par1 γ

end Leaves

/-! ## 2. The input structure from the leaves -/

/-- **`TopInputsGPPr` from the leaves, at any `ι`** (the `t2s` field `ht` is an input here; the two top theorems
below supply it from the class leaves in the two forms). -/
theorem topInputsGPPr_of_leaves (P : DisorderLaw)
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) (sp : ℕ → ℝ)
    (hTail : QFInrTopGoalR1.TailCoverLeaf P)
    (hInert : QFInrTopGoal.InertLeaf P ι)
    (hRest : QFInrTopGoal.RestLeafs P ι sp)
    (hC : CoreLeafKQ P) (hL : PadLeafKQ P .L) (hR : PadLeafKQ P .R)
    (ht : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QULt.ClsStepB (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ 0 4000)
    (hprice : QFTyIAudit2Q.PriceIg QRPC.ConstRec.new P) :
    QFTyIAudit2Q.TopInputsGPPr QRPC.ConstRec.new P ι :=
  ⟨QFClsW9C.cls_field_of_cover P ι hTail, hInert,
    QFT2sKeyCGeoTop.geoField_of_t2s_S P ι sp
      (fun γ hγ => QFT2sAuditR2.collarStripPtS_of_SQ QRPC.ConstRec.new
        (QFT2sAuditR2.collarStripPtSQ_of_three QRPC.ConstRec.new hγ (hC γ hγ) (hL γ hγ) (hR γ hγ)))
      ht hRest,
    ht, hprice⟩

/-! ## 3. The common target -/

/-- **COMMON TARGET (1), class pad leaves at booking level.** `QAStatement P` at `ι = ⊤` (no inert hypothesis),
through `QFTyIAudit2Q.qaStatement_3Q_topKP_pr`. -/
theorem qaStatement_of_leavesR3_top (P : DisorderLaw) (sp : ℕ → ℝ)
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
    -- cls
    (hTail : QFInrTopGoalR1.TailCoverLeaf P)
    -- geo: (SEP) from inert, W4-W7 ring-frozen from geo
    (hSep : QFInrTopGoalR2S.SepLeafs P (fun _ => QRCI.iTop) sp)
    (hRestR : QFInrTopGoalR2S.RestRingLeafs P (fun _ => QRCI.iTop) sp)
    -- geo / collar strip: the three point leaves at the keys `KQ`
    (hC : CoreLeafKQ P) (hL : PadLeafKQ P .L) (hR : PadLeafKQ P .R)
    -- t2s: the three class leaves at `0 4000`
    (hcC : ClsCoreLeaf P) (hcL : ClsPadLeaf P .L) (hcR : ClsPadLeaf P .R)
    -- typeI: the T1 pair and `RadDLeaf`
    (ht1 : T1PairLeaf P) (hrad : QFTyITop.RadDLeaf QRPC.ConstRec.new P) :
    ImbrieModel.QAStatement P :=
  QFTyIAudit2Q.qaStatement_3Q_topKP_pr P (fun _ => QRCI.iTop) hK ha hj hl hr hops window
    (topInputsGPPr_of_leaves P (fun _ => QRCI.iTop) sp hTail
      (fun γ _ => QFInrTop.inertSelWg_geoIP_top (Crec := QRPC.ConstRec.new) P γ)
      (QFInrTopGoalR2S.restLeafs_of_sep P _ sp hSep hRestR) hC hL hR
      (QFT2sAuditR2.t2s_of_three QRPC.ConstRec.new P QUConst.qStar hcC hcL hcR)
      (QFTyIAudit2Q.priceIg_of_t1 ht1 hrad))

/-- **COMMON TARGET (2), class pad leaves at atom level** (`QFT2sR3Frz.t2s_of_cmp`): the class pad leaves
`ClsPadBookB .L / .R` are replaced by, for both sides, the geometric steps `ClsPadGeoCStmt`, `ClsPadGeoFStmt` and
the atom-level comparisons `ClsPadCmpC`, `ClsPadCmpF`. -/
theorem qaStatement_of_leavesR3_cmp (P : DisorderLaw) (sp : ℕ → ℝ)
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
    -- cls
    (hTail : QFInrTopGoalR1.TailCoverLeaf P)
    -- geo
    (hSep : QFInrTopGoalR2S.SepLeafs P (fun _ => QRCI.iTop) sp)
    (hRestR : QFInrTopGoalR2S.RestRingLeafs P (fun _ => QRCI.iTop) sp)
    (hC : CoreLeafKQ P) (hL : PadLeafKQ P .L) (hR : PadLeafKQ P .R)
    -- t2s: class core, geometric steps and atom-level comparisons
    (hcC : ClsCoreLeaf P)
    (hgC : ∀ s γ, QFT2sR3Frz.ClsPadGeoCStmt QRPC.ConstRec.new s P QUConst.qStar γ)
    (hgF : ∀ s γ, QFT2sR3Frz.ClsPadGeoFStmt QRPC.ConstRec.new s P QUConst.qStar γ)
    (hmC : ∀ s γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QFT2sR3Frz.ClsPadCmpC s (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ
        0 4000)
    (hmF : ∀ s γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QFT2sR3Frz.ClsPadCmpF s (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ
        0 4000)
    -- typeI
    (ht1 : T1PairLeaf P) (hrad : QFTyITop.RadDLeaf QRPC.ConstRec.new P) :
    ImbrieModel.QAStatement P :=
  QFTyIAudit2Q.qaStatement_3Q_topKP_pr P (fun _ => QRCI.iTop) hK ha hj hl hr hops window
    (topInputsGPPr_of_leaves P (fun _ => QRCI.iTop) sp hTail
      (fun γ _ => QFInrTop.inertSelWg_geoIP_top (Crec := QRPC.ConstRec.new) P γ)
      (QFInrTopGoalR2S.restLeafs_of_sep P _ sp hSep hRestR) hC hL hR
      (QFT2sR3Frz.t2s_of_cmp QRPC.ConstRec.new P QUConst.qStar hcC hgC hgF hmC hmF)
      (QFTyIAudit2Q.priceIg_of_t1 ht1 hrad))

end QFT2sGoal
