import imbrie.QFInrSepS
import imbrie.QFT2sAuditR3

/-! # QFInrTopGoalR3 · final assembly, round 3: the fork top with the price field, both price tops at `ι = ⊤`,
and targets at the level of geo's `RestRecS` (sum form), with and without (SEP)

Inert lead (Opus; final assembly), round 3. New file; nothing existing is edited. Log: `QF_INR_log_r3.md` §§1–3.

**§1 The fork top with the Type I price field** (main thread, SYNC 02:55: "the same one-field change for the fork
top" was unassigned). `QRGF.qaStatement_topMgPF` reads its field `typeI : QRSM.TypeISrcg` only through
`QRSM.price_of_srcg` (`QRGFTop.lean`, last argument of `remainingGECg_of_bxF`), and `QFTyIAudit2Q.PriceIg` is that
conclusion verbatim. `TopInputsGPFPr` = `QRGF.TopInputsGPFg` with `typeI : PriceIg`; `topInputsGPFPr_of` (the old
structure gives the new one); `qaStatement_topMgPF_pr`, `qaStatement_WMgPF_pr`, **`qaStatement_3Q_topKPF_pr`**
(the same proofs with `h.typeI` in place of `QRSM.price_of_srcg h.typeI`).

**§2 Item (1) at the price tops**: `TopInputsGPPrT`, `TopInputsGPFPrT` (the price structures without `inert`, every
field at `ι = ⊤`); **`qaStatement_3Q_topKP_pr_top`**, **`qaStatement_3Q_topKPF_pr_top`** (inert discharged by
`QFInrTop.inertSelWg_geoIP_top`).

**§3 Targets at the level of `RestRecS`** over `TopInputsGPPr`, at `ι = ⊤`. NOT the common target: after geo's
audit of round 3 (SYNC 04:27, D-G4) the common target of record is `QFGeoGoalR3.qaStatement_of_leavesR3G`, which
goes one level further down (geo's row leaf `QFGeoAuditR3Top.RowRecP`, `GaugeFactsC`, `LedS`). The two theorems
below are the intermediate forms, for a proof of `RestRecS` that does not go through `RowLeafP`:
* `qaStatement_of_restS`: the t2s lead's `QFT2sAuditR3.qaStatement_of_leavesR3` with geo's analytic leaf replaced
  by `QFGeoAggTop.RestRecS` (route `QFGeoAggTop.geoField_of_restS`);
* `qaStatement_of_restSRing`: the same with `RestRecS` split by (SEP) into `SepLeafs` and `RestSRingLeafs`
  (W5, W6 ring-frozen, `QFInrSepS`). The ring-frozen form of geo's row leaf of record is `QFInrSepR`;
* fork, at `ι = ⊤`: **`qaStatement_of_leavesFR3_top`** over `TopInputsGPFPr` (`measRow` discharged by geo's
  `QFGeoMeas`, typeI by `QFTyIAudit2Q.priceIg_of_t1`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal Matrix.Norms.L2Operator
open MeasureTheory Set
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPCyl QPRun QPEvents QPObs QPLadder QPT1Def
  QPConstEx QXFinal QXFinal2 QPBXM QPT2Cat QPT2Cover QPT2Code QPBXT QPBXTC CLEx
open QPT1Price QPT1PriceCount QPT1PriceRow QPRLT1 QPRLK QXFinal3 QPD4 QRD4
open QPBXTCLink QPBXEncGRun QPBXEncGNowB QPBXTCCertP QPMerge QPGeoFz QPBXTCCertY QPBXTCCertYC QPBXTCCls
  QPClsWin QPPiv9a QUY2Erase QPSpine QPPiv9b QPBXTCStop QPBXTCSel QPBXTCCert
open QPGateC

namespace QFInrTopGoalR3

/-! ## 1. The fork top with the price field -/

/-- **`QRGF.TopInputsGPFg` with the field `typeI` replaced by the price bound `QFTyIAudit2Q.PriceIg`.** -/
structure TopInputsGPFPr (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw)
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) : Prop where
  cls : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
    QRYC.ClsSlotsg Crec P γ (QRGeoKP.geoIP (F3g Crec P QUConst.qStar) γ (ι γ))
  inert : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
    (QRYS.InertSelWg Crec) P γ (QRGeoKP.geoIP (F3g Crec P QUConst.qStar) γ (ι γ))
  geo : ∀ γ (hγ : (F3g Crec P QUConst.qStar).InRange γ),
    QRGF.GeoOpenRgF P (QRGeoKP.geoIP (F3g Crec P QUConst.qStar) γ (ι γ)) hγ (QPSpine.ledSpg Crec P γ)
      (QPGhE.zeroClsF (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ)
  measRow : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e c h,
    Measurable ((QPGhE.semF (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ
      (QPGhE.zeroClsF (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ)).row L e c h)
  strip : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
    QRCL.ClsStrip (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ 0 4000
  typeI : QFTyIAudit2Q.PriceIg Crec P

section ForkTop
open QR3P.Gen QRGeoKP QREBRot QREBAnc QREBRotC QRGF
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **The old fork input structure gives the new one** (nothing proved against the old field is lost). -/
theorem topInputsGPFPr_of {P : DisorderLaw} {ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop}
    (h : QRGF.TopInputsGPFg Crec P ι) : TopInputsGPFPr Crec P ι :=
  ⟨h.cls, h.inert, h.geo, h.measRow, h.strip, QFTyIAudit2Q.priceIg_of_typeISrcg h.typeI⟩

/-- **`QRGF.qaStatement_topMgPF` with the price field**: the same proof, `h.typeI` in place of
`QRSM.price_of_srcg h.typeI`. -/
theorem qaStatement_topMgPF_pr (P : DisorderLaw)
    (cm : ∀ γ, CellMap (F3g Crec P QUConst.qStar) γ)
    (hinv : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → CellInv (cm γ))
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (hard : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → HardResidualBoundMg Crec P γ (cm γ))
    (hops : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → OpsBoundMg Crec P γ (cm γ) 20000)
    (window : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → LabelBoundMg Crec P γ (cm γ) 35000)
    (h : TopInputsGPFPr Crec P ι) : ImbrieModel.QAStatement P :=
  have hC : CostEqStmt := QREBRotCW2.costEq QREBAnc.flLocal QREBAnc.spineReorder
  have hB : BitsCEqStmt := QREBRotCW2.bitsCEq QREBAnc.flLocal QREBAnc.spineReorder
  QRSM.qaStatement_of_remainingGEC P
    (remainingGECg_of_bxF Crec (QUConst.condQ_qStarg (Crec := Crec) P).S_pos
      (fun γ hγ => bx_of_flowMgF P (permInv_zeroClsF _ _ γ) (cm γ) chainP wrOK_chain (hinv γ hγ) hγ
        (flowMgF P _ hC hB (cm γ) (hops γ hγ) (allRowsM_of_hardg P hC hB (cm γ) hγ (hard γ hγ)) (window γ hγ))
        (selCertF_of_clsCgP P hγ (ι γ) (QPCodex.ledgOK_spg P hγ) (h.cls γ hγ) (h.inert γ hγ) (h.geo γ hγ)
          (h.measRow γ hγ)))
      h.strip h.typeI)

/-- **`QRGF.qaStatement_WMgPF` with the price field.** -/
theorem qaStatement_WMgPF_pr (P : DisorderLaw)
    (cm : ∀ γ, CellMap (F3g Crec P QUConst.qStar) γ)
    (hinv : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → CellInv (cm γ))
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) {Ka Kj Kl Kr : ℕ}
    (hK : Ka + Kj + Kl + Kr ≤ 122716)
    (ha : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → AncBoundMg Crec P γ (cm γ) Ka)
    (hj : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → JmpBoundMg Crec P γ (cm γ) Kj)
    (hl : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → LeafBoundMg Crec P γ (cm γ) Kl)
    (hr : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → RotBoundMg Crec P γ (cm γ) Kr)
    (hops : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → OpsBoundMg Crec P γ (cm γ) 20000)
    (window : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → LabelBoundMg Crec P γ (cm γ) 35000)
    (h : TopInputsGPFPr Crec P ι) : ImbrieModel.QAStatement P :=
  qaStatement_topMgPF_pr P cm hinv ι (fun γ hγ => hardResidualM_of_partsg P (ha γ hγ) (hj γ hγ) (hl γ hγ)
    (hr γ hγ) hK) hops window h

end ForkTop

/-- **The 3Q fork top with the price field**: hypotheses as `QRGF.qaStatement_3Q_topKPF`, with `TopInputsGPFPr`
for `TopInputsGPF`. -/
theorem qaStatement_3Q_topKPF_pr (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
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
    (h : TopInputsGPFPr QRPC.ConstRec.new P ι) : ImbrieModel.QAStatement P :=
  qaStatement_WMgPF_pr P (fun γ => QR3P.cm3Q _ γ) (fun γ _ => QR3P.cellInv_cm3Q _ γ) ι hK ha hj hl hr hops
    window h

/-! ## 2. Item (1) at the two price tops: `ι = ⊤`, no inert field -/

/-- **`QFTyIAudit2Q.TopInputsGPPr` without `inert`, at `ι = ⊤`.** -/
structure TopInputsGPPrT (P : DisorderLaw) : Prop where
  cls : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
    QRYC.ClsSlotsg QRPC.ConstRec.new P γ (QRGeoKP.geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ QRCI.iTop)
  geo : ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
    (QPSpine.GeoOpenRg QRPC.ConstRec.new) P (QRGeoKP.geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ QRCI.iTop)
      hγ (QPSpine.ledSpg QRPC.ConstRec.new P γ)
  t2s : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
    QULt.ClsStepB (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ 0 4000
  typeI : QFTyIAudit2Q.PriceIg QRPC.ConstRec.new P

/-- **The price top at `ι = ⊤`**: `QFTyIAudit2Q.qaStatement_3Q_topKP_pr` with the inert field discharged. -/
theorem qaStatement_3Q_topKP_pr_top (P : DisorderLaw)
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
    (h : TopInputsGPPrT P) : ImbrieModel.QAStatement P :=
  QFTyIAudit2Q.qaStatement_3Q_topKP_pr P (fun _ => QRCI.iTop) hK ha hj hl hr hops window
    ⟨h.cls, fun γ _ => QFInrTop.inertSelWg_geoIP_top (Crec := QRPC.ConstRec.new) P γ, h.geo, h.t2s, h.typeI⟩

/-- **`TopInputsGPFPr` without `inert`, at `ι = ⊤`.** -/
structure TopInputsGPFPrT (P : DisorderLaw) : Prop where
  cls : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
    QRYC.ClsSlotsg QRPC.ConstRec.new P γ (QRGeoKP.geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ QRCI.iTop)
  geo : ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
    QRGF.GeoOpenRgF P (QRGeoKP.geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ QRCI.iTop) hγ
      (QPSpine.ledSpg QRPC.ConstRec.new P γ)
      (QPGhE.zeroClsF (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ)
  measRow : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ → ∀ L e c h,
    Measurable ((QPGhE.semF (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ
      (QPGhE.zeroClsF (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ)).row
        L e c h)
  strip : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
    QRCL.ClsStrip (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ 0 4000
  typeI : QFTyIAudit2Q.PriceIg QRPC.ConstRec.new P

/-- **The fork price top at `ι = ⊤`**: `qaStatement_3Q_topKPF_pr` with the inert field discharged. -/
theorem qaStatement_3Q_topKPF_pr_top (P : DisorderLaw)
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
    (h : TopInputsGPFPrT P) : ImbrieModel.QAStatement P :=
  qaStatement_3Q_topKPF_pr P (fun _ => QRCI.iTop) hK ha hj hl hr hops window
    ⟨h.cls, fun γ _ => QFInrTop.inertSelWg_geoIP_top (Crec := QRPC.ConstRec.new) P γ, h.geo, h.measRow, h.strip,
      h.typeI⟩

/-! ## 3. The common target -/

section Leaves
variable (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) (sp : ℕ → ℝ)

/-- **geo / geo's round-3 leaf of record** `QFGeoAggTop.RestRecS` (W4–W7 in sum form) at the parameters of
`QFGeoAggTop.geoField_of_restS`. -/
abbrev RestSLeafs : Prop :=
  ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
    QFGeoAggTop.RestRecS (Crec := QRPC.ConstRec.new) P QUConst.qStar γ
      (cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3))
      (QRGeoKP.geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ)) (QUFin.Csg QRPC.ConstRec.new hγ) 2 sp

/-- **geo / `RestRecS` with W5, W6 ring-frozen** (`QFInrSepS.RestRecSRing`), same parameters. -/
abbrev RestSRingLeafs : Prop :=
  ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
    QFInrSepS.RestRecSRing (Crec := QRPC.ConstRec.new) P QUConst.qStar γ
      (cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3))
      (QRGeoKP.geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ)) (QUFin.Csg QRPC.ConstRec.new hγ) 2 sp

/-- **`RestSLeafs` from (SEP) and the ring-frozen leaves.** (`SepLeafs` has exactly these parameters.) -/
theorem restSLeafs_of_sep (hS : QFInrTopGoalR2S.SepLeafs P ι sp) (hR : RestSRingLeafs P ι sp) :
    RestSLeafs P ι sp :=
  fun γ hγ => QFInrSepS.restRecS_of_ring _ _ _ _ _ _ _ _ (hS γ hγ) (hR γ hγ)

/-- **The converse**: under (SEP), `RestSLeafs` gives the ring-frozen leaves. -/
theorem restSRingLeafs_of (hS : QFInrTopGoalR2S.SepLeafs P ι sp) (hR : RestSLeafs P ι sp) :
    RestSRingLeafs P ι sp :=
  fun γ hγ => QFInrSepS.restRecSRing_of _ _ _ _ _ _ _ _ (hS γ hγ) (hR γ hγ)

end Leaves

/-- **`TopInputsGPPr` at `ι = ⊤` from the leaves**, geo by geo's round-3 route
(`QFGeoAggTop.geoField_of_restS`). -/
theorem topInputsGPPr_of_leavesS (P : DisorderLaw) (sp : ℕ → ℝ)
    (hTail : QFInrTopGoalR1.TailCoverLeaf P)
    (hRestS : RestSLeafs P (fun _ => QRCI.iTop) sp)
    (hC : QFT2sGoal.CoreLeafKQ P) (hL : QFT2sGoal.PadLeafKQ P .L) (hR : QFT2sGoal.PadLeafKQ P .R)
    (ht : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QULt.ClsStepB (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ 0 4000)
    (hprice : QFTyIAudit2Q.PriceIg QRPC.ConstRec.new P) :
    QFTyIAudit2Q.TopInputsGPPr QRPC.ConstRec.new P (fun _ => QRCI.iTop) :=
  ⟨QFClsW9C.cls_field_of_cover P _ hTail,
    fun γ _ => QFInrTop.inertSelWg_geoIP_top (Crec := QRPC.ConstRec.new) P γ,
    QFGeoAggTop.geoField_of_restS P (fun _ => QRCI.iTop) sp
      (fun γ hγ => QFT2sAuditR2.collarStripPtS_of_SQ QRPC.ConstRec.new
        (QFT2sAuditR2.collarStripPtSQ_of_three QRPC.ConstRec.new hγ (hC γ hγ) (hL γ hγ) (hR γ hγ)))
      ht hRestS,
    ht, hprice⟩

/-- **`QAStatement` from the leaves with geo's `RestRecS` whole** (not the common target, which is
`QFGeoGoalR3.qaStatement_of_leavesR3G`): `QFT2sAuditR3.qaStatement_of_leavesR3` with `SepLeafs`/`RestRingLeafs`
(old `RestRec`) replaced by `RestSLeafs`. -/
theorem qaStatement_of_restS (P : DisorderLaw) (sp : ℕ → ℝ)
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
    -- geo: W4–W7 in sum form (geo's round-3 leaf of record)
    (hRestS : RestSLeafs P (fun _ => QRCI.iTop) sp)
    -- collar strip (geo, t2s completed half, Type I): the three point leaves at the keys `KQ`
    (hC : QFT2sGoal.CoreLeafKQ P) (hL : QFT2sGoal.PadLeafKQ P .L) (hR : QFT2sGoal.PadLeafKQ P .R)
    -- t2s: class core, gap tests below the clock at the class point, formal comparisons
    (hcC : QFT2sGoal.ClsCoreLeaf P)
    (hT : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QFT2sR3Frz.ClsTestsStmt QRPC.ConstRec.new P QUConst.qStar γ)
    (hmF : ∀ s γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QFT2sR3Frz.ClsPadCmpF s (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ
        0 4000)
    -- typeI
    (ht1 : QFT2sGoal.T1PairLeaf P) (hrad : QFTyITop.RadDLeaf QRPC.ConstRec.new P) :
    ImbrieModel.QAStatement P :=
  QFTyIAudit2Q.qaStatement_3Q_topKP_pr P (fun _ => QRCI.iTop) hK ha hj hl hr hops window
    (topInputsGPPr_of_leavesS P sp hTail hRestS hC hL hR
      (QFT2sAuditR3.t2s_of_pt QRPC.ConstRec.new P QUConst.qStar hcC
        (fun s γ hγ => match s with
          | .L => hL γ hγ
          | .R => hR γ hγ) hT hmF)
      (QFTyIAudit2Q.priceIg_of_t1 ht1 hrad))

/-- **`qaStatement_of_restS` with geo's `RestRecS` split by (SEP)** (not the common target): `SepLeafs` (inert
lead, `QFInrSepII.SepRec`) and `RestSRingLeafs` (W5, W6 ring-frozen). -/
theorem qaStatement_of_restSRing (P : DisorderLaw) (sp : ℕ → ℝ)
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
    -- geo: (SEP) from inert; W4–W7 in sum form with W5, W6 ring-frozen from geo
    (hSep : QFInrTopGoalR2S.SepLeafs P (fun _ => QRCI.iTop) sp)
    (hRestSR : RestSRingLeafs P (fun _ => QRCI.iTop) sp)
    -- collar strip: the three point leaves at the keys `KQ`
    (hC : QFT2sGoal.CoreLeafKQ P) (hL : QFT2sGoal.PadLeafKQ P .L) (hR : QFT2sGoal.PadLeafKQ P .R)
    -- t2s
    (hcC : QFT2sGoal.ClsCoreLeaf P)
    (hT : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QFT2sR3Frz.ClsTestsStmt QRPC.ConstRec.new P QUConst.qStar γ)
    (hmF : ∀ s γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QFT2sR3Frz.ClsPadCmpF s (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ
        0 4000)
    -- typeI
    (ht1 : QFT2sGoal.T1PairLeaf P) (hrad : QFTyITop.RadDLeaf QRPC.ConstRec.new P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_restS P sp hK ha hj hl hr hops window hTail
    (restSLeafs_of_sep P _ sp hSep hRestSR) hC hL hR hcC hT hmF ht1 hrad

/-- **Common target on the fork, round 3, at `ι = ⊤`** (over `TopInputsGPFPr`): `measRow` discharged
(`QFInrTopGoalR2.measRow_new`), inert discharged, typeI from the T1 pair and `RadDLeaf`. -/
theorem qaStatement_of_leavesFR3_top (P : DisorderLaw)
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
    (hTail : QFInrTopGoalR1.TailCoverLeaf P)
    (hGeoF : QFInrTopGoal.GeoFLeaf P (fun _ => QRCI.iTop)) (hStripF : QFInrTopGoal.ClsStripLeaf P)
    (ht1 : QFT2sGoal.T1PairLeaf P) (hrad : QFTyITop.RadDLeaf QRPC.ConstRec.new P) :
    ImbrieModel.QAStatement P :=
  qaStatement_3Q_topKPF_pr P (fun _ => QRCI.iTop) hK ha hj hl hr hops window
    ⟨QFClsW9C.cls_field_of_cover P _ hTail,
      fun γ _ => QFInrTop.inertSelWg_geoIP_top (Crec := QRPC.ConstRec.new) P γ, hGeoF,
      QFInrTopGoalR2.measRow_new P, hStripF, QFTyIAudit2Q.priceIg_of_t1 ht1 hrad⟩

end QFInrTopGoalR3
