import imbrie.QFTyIAudit2Top
import imbrie.QPConstExCut
import imbrie.QPConstExPre
import imbrie.QPD4Cov
import imbrie.QPD4PriceT
import imbrie.QPRLKRow
import imbrie.QPRLKey
import imbrie.QPT2CatCode
import imbrie.QRD4
import imbrie.QXFinal
import imbrie.QXFinal2
import imbrie.QXFinal3

/-! # QFTyIAudit2Q · the replacement of the top's `typeI` field (lead, round 2)

QA workflow, Type I input, lead. Log: `imbrie/QF_TYI_log_r2.md` §7-§8. New file; nothing existing is edited.

**Finding ([paper], `QF_TYI_log_r2.md` §7).** At a degenerate key `hi e = lo e = m` (allowed by `RowWit`, which pins
only `scale e`), take a witness with a clock-0 birth `β` whose `B` ends at `m − 1` and whose site `m` is soft. The
bare bond atom `{m − 1, m}` meets `B`, so `m ∈ S` by (A2) and `β` is a local birth (`Qiv e = [m, m]`); the barrier
lemmas (`QUSup.below_wPass0`, `guardIv_hi_le`, generic in the key) give `S.hi ≤ m`. The local mask is hard
everywhere (`resBox e = ∅`), so the local start carries the live degree-2 diagonal atom of the prefix at visit
`[m, m]`, whose row `∝ γ² g_m² fδ(−2σ_m(h_m + J_m σ_{m+1}))` reads `s_{m+1}`; its booking `buf [m, m]` meets `B`.
So `QUSur.OpInLoc … 0` and `QUSur.OpInForm … 0` fail at that witness: the fields `opIn` (`QRD4S.OpInWg`) and
`opInF` of `QRSM.RowsSrcg`, and `opInF` of `QRSM.DRSrcg`, are false, hence `QRSM.TypeISrcg` is false and
`QR3P.Gen.TopInputsGP` has no inhabitant.

**Replacement proposed to the main thread.** The top reads `typeI` only through `QRSM.price_of_srcg`, i.e. as the
`price` input of `QRSM.qaStatement_of_priceg`. This file:
* §1 `PriceIg` (that input, verbatim) and `priceIg_of_typeISrcg` (the old field implies it: nothing is lost);
* §2 `TopInputsGPPr` (= `QR3P.Gen.TopInputsGPg` with `typeI : PriceIg`) and `qaStatement_3Q_topKP_pr` (the top
  theorem with the new structure, the six encoder bounds verbatim). The former consumer check `topInputsGPPr_of`
  (the old structure gives the new one) was removed as unused (now in the attic);
* §3 `priceIg_of_t1`: `PriceIg` from the T1 pair (`PrinLocT1''`, `GateLocT1`) and `RadDLeaf` (`WitAgreeLeaf` closed,
  round 1) — Type I no longer needs `OpInWg` / `opInF` as statements.

Removed as unused and now in the attic (`imbrie_attic/_removed_decls/QFTyIAudit2Q.lean`): the former `priceIg_of_r2`
(round 2's reduction re-targeted at the price field), §4 `not_isPrin_of_deg` (at a degenerate key no ordinary
record is a principal) and §5, the per-clock statements restricted to `lo e + 1 ≤ hi e` (`CollarStripPtDLtQ`,
`CollarOpInFLtQ`, `OpLocUpToQ`, `OpFormUpToQ`, their `_of` lemmas, `opInLoc_at_ptDLtQ`, `opLocUpToQ_of`,
`opFormUpToQ_of`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical NNReal Matrix.Norms.L2Operator

namespace QFTyIAudit2Q

/-! ## 1. The price field -/

section Price
open ImbrieModel QXFinal2 QXFinal3 QPD4 QPRLK
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **The Type I price bound**: verbatim the input `price` of `QRSM.qaStatement_of_priceg` at `q = qStar`
(the conclusion of `QRSM.price_of_srcg`). Proposed as the top's field `typeI`. -/
def PriceIg (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e n,
    law P (typeIC (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n) ≤
      ENNReal.ofReal (rI'' P (F3g Crec P QUConst.qStar) K1 γ ^ n)

variable {Crec}

/-- **The current field implies the proposed one** (`QRSM.price_of_srcg`). -/
theorem priceIg_of_typeISrcg {P : DisorderLaw} (h : QRSM.TypeISrcg Crec P) : PriceIg Crec P :=
  QRSM.price_of_srcg h

end Price

/-! ## 2. The top theorem with the price field -/

section Top
open ImbrieModel QPT2Cat QXFinal3

/-- **`QR3P.Gen.TopInputsGPg` with the field `typeI` replaced by the price bound `PriceIg`.** -/
structure TopInputsGPPr (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw)
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) : Prop where
  cls : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
    QRYC.ClsSlotsg Crec P γ (QRGeoKP.geoIP (F3g Crec P QUConst.qStar) γ (ι γ))
  inert : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
    (QRYS.InertSelWg Crec) P γ (QRGeoKP.geoIP (F3g Crec P QUConst.qStar) γ (ι γ))
  geo : ∀ γ (hγ : (F3g Crec P QUConst.qStar).InRange γ),
    (QPSpine.GeoOpenRg Crec) P (QRGeoKP.geoIP (F3g Crec P QUConst.qStar) γ (ι γ)) hγ (QPSpine.ledSpg Crec P γ)
  t2s : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
    QULt.ClsStepB (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ 0 4000
  typeI : PriceIg Crec P

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`QR3P.Gen.qaStatement_topMgP` with the price field**: the same proof, `QRSM.qaStatement_of_priceg` in place
of `QRSM.qaStatement_of_bxg` (which reads `typeI` only through `QRSM.price_of_srcg`). -/
theorem qaStatement_topMgP_pr (P : DisorderLaw)
    (cm : ∀ γ, QR3P.Gen.CellMap (F3g Crec P QUConst.qStar) γ)
    (hinv : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → QR3P.Gen.CellInv (cm γ))
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (hard : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → QR3P.Gen.HardResidualBoundMg Crec P γ (cm γ))
    (hops : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → QR3P.Gen.OpsBoundMg Crec P γ (cm γ) 20000)
    (window : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → QR3P.Gen.LabelBoundMg Crec P γ (cm γ) 35000)
    (h : TopInputsGPPr Crec P ι) : ImbrieModel.QAStatement P :=
  have hC : QREBAnc.CostEqStmt := QREBRotCW2.costEq QREBAnc.flLocal QREBAnc.spineReorder
  have hB : QREBAnc.BitsCEqStmt := QREBRotCW2.bitsCEq QREBAnc.flLocal QREBAnc.spineReorder
  QRSM.qaStatement_of_priceg (QUConst.condQ_qStarg (Crec := Crec) P).S_pos
    (fun γ hγ => QR3P.Gen.bx_of_flowMg P (cm γ) QREBRot.chainP QREBRotC.wrOK_chain (hinv γ hγ) hγ
      (QR3P.Gen.flowMg P hC hB (cm γ) (hops γ hγ)
        (QR3P.Gen.allRowsM_of_hardg P hC hB (cm γ) hγ (hard γ hγ)) (window γ hγ))
      (QR3P.Gen.selCertG_of_clsCgP P hγ (ι γ) (QPCodex.ledgOK_spg P hγ) (h.cls γ hγ) (h.inert γ hγ)
        (h.geo γ hγ)))
    (QULt.t2_rl_F3Lg P QUConst.qStar (by norm_num) (by norm_num) (by norm_num) h.t2s) h.typeI

/-- **`QR3P.Gen.qaStatement_3Q_topKP` with the price field** (the six encoder bounds verbatim). -/
theorem qaStatement_3Q_topKP_pr (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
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
    (h : TopInputsGPPr QRPC.ConstRec.new P ι) : ImbrieModel.QAStatement P :=
  qaStatement_topMgP_pr P (fun γ => QR3P.cm3Q _ γ) (fun γ _ => QR3P.cellInv_cm3Q _ γ) ι
    (fun γ hγ => QR3P.Gen.hardResidualM_of_partsg P (ha γ hγ) (hj γ hγ) (hl γ hγ) (hr γ hγ) hK) hops window h

end Top

/-! ## 3. The price from the T1 pair and `RadDLeaf` -/

section T1
open ImbrieModel PX QPRLK QXFinal QXFinal3 QXFinal2 QPD4 QRD4 QPConstEx
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`PriceIg` from the T1 pair and `RadDLeaf`**: the proof of `QRSM.price_of_rowsg` with the pair an input
(instead of `QRD4S.t1Cons_of_opInWg` of the fields `opIn`, `opInF`) and `rows_late` by
`QFTyITop.rowsLateC_qStar_noChartg` (`WitAgreeLeaf` closed by `QFTyIWitLeaf.witAgreeLeaf`, round 1). -/
theorem priceIg_of_t1 {P : DisorderLaw}
    (ht1 : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      PrinLocT1'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ ∧
        QPRLVGate.GateLocT1 (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)
    (hrad : QFTyITop.RadDLeaf Crec P) : PriceIg Crec P := by
  intro γ hγ L e n
  have hpos : 0 < (εX3g Crec) P QUConst.qStar :=
    εX3g_pos (C := Crec) P _ (QUConst.condQ_qStarg (Crec := Crec) P).S_pos
  have hCd : (0 : ℝ) ≤ (F3g Crec P QUConst.qStar).Cdim := by
    have := Cdim_ge P.densityBound (min (e26 P.densityBound) (εX3g Crec P QUConst.qStar))
    show (0 : ℝ) ≤ (FTc P.densityBound (min (e26 P.densityBound) (εX3g Crec P QUConst.qStar))).Cdim
    linarith
  have hlate := QFTyITop.rowsLateC_qStar_noChartg hγ (ht1 γ hγ).1 (ht1 γ hγ).2
    (fun L e n r hL => QFTyIWitLeaf.witAgreeLeaf Crec P γ hγ L e n r hL) (hrad γ hγ)
  have hT : T1HypC'' P (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ K1 :=
    t1HypC''_of_certs (legal_X _ hγ) (consts_X _ hpos P le_rfl).tau_pos
      QUConst.qStar.par1.ϑ_one (QPCBoxEx.r1_c _ _) (QPCBoxEx.seed_c _ _) K1
      (by norm_num [K1]) (by norm_num [K1]) ((consts_X _ hpos P le_rfl).sched_P γ) hCd
      (rows_of_lateCg QPMRStar.parBorel_qStar hγ (ht1 γ hγ).1 (ht1 γ hγ).2 hlate)
  exact typeIC_price (legal_X _ hγ) (consts_X _ hpos P le_rfl).tau_pos QUConst.qStar.par1.ϑ_one hT L e n

end T1

end QFTyIAudit2Q
