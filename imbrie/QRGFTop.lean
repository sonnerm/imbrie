import imbrie.QR3PPly
import imbrie.QRGeoKP
import imbrie.QRYC
import imbrie.QRGFBX
import imbrie.QRSME
import imbrie.QRGFT2
import imbrie.QRGFRLT2
import imbrie.QPS8Dom
import imbrie.QPBXTCCert
import imbrie.QPBXTCLinkF3
import imbrie.QPConstExT2
import imbrie.QPD4Cov
import imbrie.QPGeoFzRows
import imbrie.QPRLKey
import imbrie.QPT2CatCode
import imbrie.QR3PEncD
import imbrie.QREBAnc
import imbrie.QREBRot
import imbrie.QREBRotCW
import imbrie.QXFinal
import imbrie.QXFinal2
import imbrie.QXFinal3

/-! # QRGFTop · the sibling top on the ghost-filtered class semantics `semF zeroClsF`

Log: `imbrie/QR_GF_log.md`. New file; nothing edited.

`QR3P.Gen.qaStatement_3Q_topKP` goes `GeoOpenRg → SelCertGStmt → BXTheoremG (kept_filtG) → RemainingGC`.  Here:
`GeoOpenRgF zeroClsF → SelCertFStmt zeroClsF → BXTheoremGF zeroClsF (kept_filtF) → RemainingGEC` (typeIC for Type I,
`typeIIS (semF zeroClsF)` for Type II; the cover from `QPGhE.toCoverHypS` with the certificate from `kept_filtF`,
the domain/row obligation from `QRGF.rlT2HypF_F3g ⇐ ClsStepF ⇐ QRCL.ClsStrip`).  The top takes no `BXTheoremG`,
`filtG` or `ClsStepB`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel QPConstEx QXFinal QXFinal2 QPT2Cat
open QPRLK QXFinal3 QPD4
open QPBXTCLink QPGeoFz QPBXTCCert

namespace QRGF

/-! ## 1. `RemainingGEC` from `BXTheoremGF` -/

section Rem
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec] {P : DisorderLaw}

/-- **`RemainingGEC P` at the `F3g Crec` family** from `BXTheoremGF zeroClsF`, the collar strip at the ghost
filter and the Type I price (twin of `QRSM.remainingGEC_of_price`, with `kept_filtF` in place of `CertF`). -/
def remainingGECg_of_bxF (hS : 0 < (QUConst.qStar).S)
    (bx : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      BXTheoremGF (QPGhE.zeroClsF (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ)
        (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ (cBXg Crec QUConst.qStar))
    (strip : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QRCL.ClsStrip (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ 0 4000)
    (price : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e n,
      law P (typeIC (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n) ≤
        ENNReal.ofReal (rI'' P (F3g Crec P QUConst.qStar) K1 γ ^ n)) :
    QRSM.RemainingGEC P where
  εx := (εX3g Crec) P QUConst.qStar
  εx_pos := εX3g_pos (C := Crec) P QUConst.qStar hS
  par1 := QUConst.qStar.par1
  rI := rI'' P (F3g Crec P QUConst.qStar) K1
  rI_nonneg := fun γ hγ => rI''_nonneg P _ K1 γ (eps_X hγ).1
  rI_band := fun γ hγ => by
    have hε := (eps_X hγ).1
    refine rI''_band P _ K1 γ lamT (by rw [etaI_eq]; exact ηI_pos) hε ?_
    rw [etaI_eq, EI''_eq]
    have h1 : epsOf γ < min (e26 P.densityBound) (εX3g Crec P QUConst.qStar) :=
      eps_lt_x (FX_pos (εX3g_pos (C := Crec) P QUConst.qStar hS)) hγ
    have h2 : min (e26 P.densityBound) (εX3g Crec P QUConst.qStar) ≤ eI3 P :=
      (min_le_right _ _).trans (εX3g_le_I (C := Crec) P QUConst.qStar)
    exact (h1.le.trans h2 : epsOf γ ≤ eI3 P)
  typeI_price := fun γ hγ => price γ hγ
  t2 := QPConstEx.t2SideOfg P QUConst.qStar.par1 (EencOf_nonneg QUConst.qStar)
    (εX3g_pos (C := Crec) P QUConst.qStar hS) (εX3g_le_II (C := Crec) P QUConst.qStar)
  typeII_cover := fun γ hγ =>
    QPGhE.typeIIS_cover (legal_X _ hγ)
      (QPGhE.toCoverHypS (T3g Crec P QUConst.qStar) (legal_X _ hγ)
        (actualBXGF (QPGhE.zeroClsF (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ)
          (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ (cBXg Crec QUConst.qStar))
        (countHyp_actualGF (legal_X _ hγ) (QPCBoxEx.r1_c _ _) (QPCBoxEx.seed_c _ _) QUConst.qStar.M
          (bx γ hγ))
        (ecat_ge3g (C := Crec) P QUConst.qStar)
        (cert_actualGF (bx γ hγ))
        (budget_actualGF (bx γ hγ) (by show 2 * (CT2 / 2) ≤ CT2; linarith) le_rfl le_rfl le_rfl
          (eps_X hγ).1 (eps_X hγ).2 (τT_pos _) (τT_le_one _) (kappa_nonnegg (C := Crec) P QUConst.qStar γ))
        (QRS6E.coverOblS_semF_of_rlF (legal_X _ hγ) (T2ofg_ϑ_one Crec _ _ _) rfl (τT_pos _) _
          (QRGF.rlT2HypF_F3g P QUConst.qStar hγ (cp := 4000) (r0 := 0) (by norm_num) le_rfl
            (by norm_num) (QRGF.clsStepF_of_strip_F3g P QUConst.qStar hγ (strip γ hγ))
            (QRGF.rqT2B_F3g_top P QUConst.qStar hγ))
          (rowsOK_actualGF (bx γ hγ)) (pivOK_actualGF (bx γ hγ))))
  ctx := fun _ hγ => ctx_of_all (QPCBoxEx.ctxAll_fin P.densityBound hγ)
  box_len := fun _ hγ =>
    box_len_of_ctx (consts_X _ (εX3g_pos (C := Crec) P QUConst.qStar hS) P le_rfl) rfl rfl
      (QPCBoxEx.ctxAll_fin P.densityBound hγ)
  gapOwner := fun _ hγ =>
    QPCI.gapOwner
      (QPCI.ciHyp_run (legal_X _ hγ)
        (QPConstExRate.rateHyp_X P.densityBound hS (εX3g_pos (C := Crec) P QUConst.qStar hS)
          (εX3g_le_rate (C := Crec) P QUConst.qStar) hγ)
        (QPCI.Reg.scene_FX_all P.densityBound hS.le (εX3g_pos (C := Crec) P QUConst.qStar hS)
          (εX3g_le_All (C := Crec) P QUConst.qStar) hγ (QPCI.Iso.isoHyp_FX P.densityBound hγ))
        (QPConstExCI.epsCI_X P.densityBound hS.le QPCI.Reg.CremX_nonneg
          (εX3g_pos (C := Crec) P QUConst.qStar hS) (εX3g_le_CI (C := Crec) P QUConst.qStar) hγ)
        (QPConstExCI.dimC_X P.densityBound (εX3g Crec P QUConst.qStar)))
      (consts_X _ (εX3g_pos (C := Crec) P QUConst.qStar hS) P le_rfl) (keyConsts_c _ _)
      (QPFacts.runFacts (legal_X _ hγ)) (QPRaise.runExtra_of_legal (legal_X _ hγ))
  compile := QPCompRun.remaining_compile P (εX3g_pos (C := Crec) P QUConst.qStar hS)

end Rem

/-! ## 2. SEL-CERT on `semF zeroClsF` from the top inputs -/

section Sel
open QRGeoKP

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
include hγ

/-- **SEL-CERT on the ghost-filtered semantics at `geoIP`** (twin of `QR3P.Gen.selCertG_of_clsCgP`):
Y-TRI from the class/inert inputs (they read no row values), the lines from `GeoOpenRgF` (`linesF_of_geo`,
`G.cg ≤ 1`), MEAS from the Borel domain `QPS8.measurableSet_domF_zero` and the Borel rows `hM`. -/
theorem selCertF_of_clsCgP (ι : T2Class → KRow → PX.FH.BirthRec → Prop) {Ld : Ledg}
    (hL : LedgOK Ld (QUFin.Csg Crec hγ))
    (hC : QRYC.ClsSlotsg Crec P γ (geoIP (F3g Crec P QUConst.qStar) γ ι))
    (hI : (QRYS.InertSelWg Crec) P γ (geoIP (F3g Crec P QUConst.qStar) γ ι))
    (hG : GeoOpenRgF P (geoIP (F3g Crec P QUConst.qStar) γ ι) hγ Ld
      (QPGhE.zeroClsF (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ))
    (hM : ∀ L e c h, Measurable ((QPGhE.semF (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ
      (QPGhE.zeroClsF (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ)).row L e c h)) :
    SelCertFStmt (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (T3g Crec P QUConst.qStar) (QPBXY.kTg Crec)
      (QPGhE.zeroClsF (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ) := by
  obtain ⟨cls, hS⟩ := hC
  have hY := QRNV.yTri_F3C_selYSg P hγ (yThrF3C_geoIPg P hγ ι) cls hS (hI cls hS)
  have hTL := QPBXTCCresFin.treeLink_F3Og (Pd := P) (q := QUConst.qStar) hγ
  refine selCertF_of_partsJ (QPConstEx.K2g_legal Crec P.densityBound).V_nonneg ?_ ?_ hY
    (linesF_of_geo P hγ (le_of_eq (geoIP_cg _ γ ι)) hL hG) ?_
  · intro L ω j i t hf pv τ hτ keep
    exact recRows_lexg hγ hf (hTL L ω j i t hf) hτ pv keep
  · intro L ω j i t hf
    exact coords_F3g P QUConst.qStar (QUConst.condQ_qStarg (Crec := Crec) P).S_pos hγ L ω j i t hf
  · intro L ω j i t _ pv τ _ _ keep
    exact ⟨QPS8.measurableSet_domF_zero _ _ γ L _ _ (QPMR.dBorel_F3g (Crec := Crec) P QUConst.qStar L)
      QPMRStar.parBorel_qStar, fun h => hM L _ _ h⟩

end Sel

/-! ## 3. The top inputs and the sibling top -/

/-- **`TopInputsGPg` on the ghost-filtered semantics**: `cls`, `inert`, `typeI` verbatim; `geo` is `GeoOpenRgF`
at `zeroClsF` (the M12 statements on `semF zeroClsF`), plus Borel rows of `semF zeroClsF` (`measRow`) and the
collar strip at the ghost filter (`strip`, replacing `t2s : ClsStepB`). -/
structure TopInputsGPFg (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw)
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
  typeI : (QRSM.TypeISrcg Crec) P

abbrev TopInputsGPF (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) : Prop :=
  TopInputsGPFg QRPC.ConstRec.new P ι

section Top
open QR3P.Gen QREBRot QREBAnc QREBRotC
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)
local notation "F" => (F3g Crec) P QUConst.qStar

theorem qaStatement_topMgPF (cm : ∀ γ, CellMap F γ) (hinv : ∀ γ, (F).InRange γ → CellInv (cm γ))
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (hard : ∀ γ, (F).InRange γ → HardResidualBoundMg Crec P γ (cm γ))
    (hops : ∀ γ, (F).InRange γ → OpsBoundMg Crec P γ (cm γ) 20000)
    (window : ∀ γ, (F).InRange γ → LabelBoundMg Crec P γ (cm γ) 35000)
    (h : TopInputsGPFg Crec P ι) : ImbrieModel.QAStatement P :=
  have hC : CostEqStmt := QREBRotCW2.costEq QREBAnc.flLocal QREBAnc.spineReorder
  have hB : BitsCEqStmt := QREBRotCW2.bitsCEq QREBAnc.flLocal QREBAnc.spineReorder
  QRSM.qaStatement_of_remainingGEC P
    (remainingGECg_of_bxF Crec (QUConst.condQ_qStarg (Crec := Crec) P).S_pos
      (fun γ hγ => bx_of_flowMgF P (permInv_zeroClsF _ _ γ) (cm γ) chainP wrOK_chain (hinv γ hγ) hγ
        (flowMgF P _ hC hB (cm γ) (hops γ hγ) (allRowsM_of_hardg P hC hB (cm γ) hγ (hard γ hγ)) (window γ hγ))
        (selCertF_of_clsCgP P hγ (ι γ) (QPCodex.ledgOK_spg P hγ) (h.cls γ hγ) (h.inert γ hγ) (h.geo γ hγ)
          (h.measRow γ hγ)))
      h.strip (QRSM.price_of_srcg h.typeI))

theorem qaStatement_WMgPF (cm : ∀ γ, CellMap F γ) (hinv : ∀ γ, (F).InRange γ → CellInv (cm γ))
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) {Ka Kj Kl Kr : ℕ}
    (hK : Ka + Kj + Kl + Kr ≤ 122716)
    (ha : ∀ γ, (F).InRange γ → AncBoundMg Crec P γ (cm γ) Ka)
    (hj : ∀ γ, (F).InRange γ → JmpBoundMg Crec P γ (cm γ) Kj)
    (hl : ∀ γ, (F).InRange γ → LeafBoundMg Crec P γ (cm γ) Kl)
    (hr : ∀ γ, (F).InRange γ → RotBoundMg Crec P γ (cm γ) Kr)
    (hops : ∀ γ, (F).InRange γ → OpsBoundMg Crec P γ (cm γ) 20000)
    (window : ∀ γ, (F).InRange γ → LabelBoundMg Crec P γ (cm γ) 35000)
    (h : TopInputsGPFg Crec P ι) : ImbrieModel.QAStatement P :=
  qaStatement_topMgPF P cm hinv ι (fun γ hγ => hardResidualM_of_partsg P (ha γ hγ) (hj γ hγ) (hl γ hγ)
    (hr γ hγ) hK) hops window h

end Top

/-- **The 3Q top on the ghost-filtered class semantics**: hypotheses as `QR3P.Gen.qaStatement_3Q_topKP`, with
`TopInputsGPF` for `TopInputsGP`. -/
theorem qaStatement_3Q_topKPF (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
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
    (h : TopInputsGPF P ι) : ImbrieModel.QAStatement P :=
  qaStatement_WMgPF P (fun γ => QR3P.cm3Q _ γ) (fun γ _ => QR3P.cellInv_cm3Q _ γ) ι hK ha hj hl hr hops
    window h

end QRGF
