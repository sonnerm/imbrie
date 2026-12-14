import imbrie.QRGeoKP
import imbrie.QRGCFields
import imbrie.QR3PPly
import imbrie.QR3PEncD
import imbrie.QPT2CatDef
import imbrie.QPBXTCLinkF3
import imbrie.QPSpineSel
import imbrie.QPGeoFzNum
import imbrie.QPBXTCCertPL
import imbrie.QXFinal3
import imbrie.QPClsWin
import imbrie.QPPiv9aRep
import imbrie.QREBRot
import imbrie.QREBAncB
import imbrie.QREBRotCW

/-! # QRGenTopKP · the generic top with `geo` at `safeK⁺` (M12 decision D1, top half)

Log: `QR_GEOKP_log.md`. New file; nothing edited.

`TopInputsGPg` is `QR3P.Gen.TopInputsGSg` with every `geoI … (ι γ)` replaced by `QRGeoKP.geoIP … (ι γ)`.  The proof of
the top is that of `qaStatement_topMgS`; the one geometry-specific step (`QRYC.selInputsCGS_of_clsCg`) is re-done at
`geoIP` (it reads `G` only through the hypotheses `cls`, `inert`, `geo` and `cg`). No new hypothesis. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel QPT2Cat
open QPBXTCLink QPSpine QPGeoFz QPBXTCCertP QXFinal3
open QPClsWin
  QPPiv9a

namespace QR3P.Gen
open QREBRot QREBAnc QREBRotC QRGeoKP

section Sel
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
include hγ

/-- `QRYC.selInputsCGS_of_clsCg` at `geoIP`. -/
theorem selInputsCGS_of_clsCgP (ι : T2Class → KRow → PX.FH.BirthRec → Prop) {Ld : Ledg}
    (hL : LedgOK Ld (QUFin.Csg Crec hγ))
    (hC : QRYC.ClsSlotsg Crec P γ (geoIP (F3g Crec P QUConst.qStar) γ ι))
    (hI : (QRYS.InertSelWg Crec) P γ (geoIP (F3g Crec P QUConst.qStar) γ ι))
    (hG : (GeoOpenRg Crec) P (geoIP (F3g Crec P QUConst.qStar) γ ι) hγ Ld) :
    (QRYS.SelInputsCGSg Crec) P γ := by
  obtain ⟨cls, hS⟩ := hC
  obtain ⟨Λp, hF, hHom, hLG, hR⟩ := hG
  exact ⟨geoIP (F3g Crec P QUConst.qStar) γ ι, (QUFin.Csg Crec hγ) , 2, (QUFin.βBsg Crec) P, 9 / 10,
    (uFzg Crec) P γ, (vFzg Crec) P γ, (KFzg Crec) P γ, (δFzg Crec) P γ, cls, Λp, le_of_eq (geoIP_cg _ γ ι),
    yThrF3C_geoIPg P hγ ι, hS, hI cls hS, hF, hHom, hLG,
    fun L ω j i t hf pv τ hτ hne keep => frozenRowsJG_of_D hL (hR L ω j i t hf pv τ hτ hne keep)⟩

theorem selCertG_of_clsCgP (ι : T2Class → KRow → PX.FH.BirthRec → Prop) {Ld : Ledg}
    (hL : LedgOK Ld (QUFin.Csg Crec hγ))
    (hC : QRYC.ClsSlotsg Crec P γ (geoIP (F3g Crec P QUConst.qStar) γ ι))
    (hI : (QRYS.InertSelWg Crec) P γ (geoIP (F3g Crec P QUConst.qStar) γ ι))
    (hG : (GeoOpenRg Crec) P (geoIP (F3g Crec P QUConst.qStar) γ ι) hγ Ld) :
    QPGateC.SelCertGStmt (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (T3g Crec P QUConst.qStar) (QPBXY.kTg Crec) :=
  QRYS.selCertG_routeCGSg P hγ (selInputsCGS_of_clsCgP P hγ ι hL hC hI hG)

end Sel

/-- `TopInputsGSg` with `geo` (and the class/inert fields) at `geoIP` (`safeK⁺`, `c⁺ = 318`). -/
structure TopInputsGPg (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw)
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) : Prop where
  cls : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
    QRYC.ClsSlotsg Crec P γ (geoIP (F3g Crec P QUConst.qStar) γ (ι γ))
  inert : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
    (QRYS.InertSelWg Crec) P γ (geoIP (F3g Crec P QUConst.qStar) γ (ι γ))
  geo : ∀ γ (hγ : (F3g Crec P QUConst.qStar).InRange γ),
    (GeoOpenRg Crec) P (geoIP (F3g Crec P QUConst.qStar) γ (ι γ)) hγ (ledSpg Crec P γ)
  t2s : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
    QULt.ClsStepB (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ 0 4000
  typeI : (QRSM.TypeISrcg Crec) P

abbrev TopInputsGP (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) : Prop :=
  TopInputsGPg QRPC.ConstRec.new P ι

section Top
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)
local notation "F" => (F3g Crec) P QUConst.qStar

theorem qaStatement_topMgP (cm : ∀ γ, CellMap F γ) (hinv : ∀ γ, (F).InRange γ → CellInv (cm γ))
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (hard : ∀ γ, (F).InRange γ → HardResidualBoundMg Crec P γ (cm γ))
    (hops : ∀ γ, (F).InRange γ → OpsBoundMg Crec P γ (cm γ) 20000)
    (window : ∀ γ, (F).InRange γ → LabelBoundMg Crec P γ (cm γ) 35000)
    (h : TopInputsGPg Crec P ι) : ImbrieModel.QAStatement P :=
  have hC : CostEqStmt := QREBRotCW2.costEq QREBAnc.flLocal QREBAnc.spineReorder
  have hB : BitsCEqStmt := QREBRotCW2.bitsCEq QREBAnc.flLocal QREBAnc.spineReorder
  QRSM.qaStatement_of_bxg P (fun γ hγ => bx_of_flowMg P (cm γ) chainP wrOK_chain (hinv γ hγ) hγ
    (flowMg P hC hB (cm γ) (hops γ hγ) (allRowsM_of_hardg P hC hB (cm γ) hγ (hard γ hγ)) (window γ hγ))
    (selCertG_of_clsCgP P hγ (ι γ) (QPCodex.ledgOK_spg P hγ) (h.cls γ hγ) (h.inert γ hγ) (h.geo γ hγ)))
    h.t2s h.typeI

theorem qaStatement_WMgP (cm : ∀ γ, CellMap F γ) (hinv : ∀ γ, (F).InRange γ → CellInv (cm γ))
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) {Ka Kj Kl Kr : ℕ}
    (hK : Ka + Kj + Kl + Kr ≤ 122716)
    (ha : ∀ γ, (F).InRange γ → AncBoundMg Crec P γ (cm γ) Ka)
    (hj : ∀ γ, (F).InRange γ → JmpBoundMg Crec P γ (cm γ) Kj)
    (hl : ∀ γ, (F).InRange γ → LeafBoundMg Crec P γ (cm γ) Kl)
    (hr : ∀ γ, (F).InRange γ → RotBoundMg Crec P γ (cm γ) Kr)
    (hops : ∀ γ, (F).InRange γ → OpsBoundMg Crec P γ (cm γ) 20000)
    (window : ∀ γ, (F).InRange γ → LabelBoundMg Crec P γ (cm γ) 35000)
    (h : TopInputsGPg Crec P ι) : ImbrieModel.QAStatement P :=
  qaStatement_topMgP P cm hinv ι (fun γ hγ => hardResidualM_of_partsg P (ha γ hγ) (hj γ hγ) (hl γ hγ)
    (hr γ hγ) hK) hops window h

end Top

/-- **The 3Q top with `geo` at `safeK⁺`**: hypotheses as `qaStatement_3Q_topS`, with `TopInputsGP` for `TopInputsGS`. -/
theorem qaStatement_3Q_topKP (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    {Ka Kj Kl Kr : ℕ} (hK : Ka + Kj + Kl + Kr ≤ 122716)
    (ha : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      AncBoundMg QRPC.ConstRec.new P γ (cm3Q _ γ) Ka)
    (hj : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      JmpBoundMg QRPC.ConstRec.new P γ (cm3Q _ γ) Kj)
    (hl : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      LeafBoundMg QRPC.ConstRec.new P γ (cm3Q _ γ) Kl)
    (hr : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      RotBoundMg QRPC.ConstRec.new P γ (cm3Q _ γ) Kr)
    (hops : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      OpsBoundMg QRPC.ConstRec.new P γ (cm3Q _ γ) 20000)
    (window : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      LabelBoundMg QRPC.ConstRec.new P γ (cm3Q _ γ) 35000)
    (h : TopInputsGP P ι) : ImbrieModel.QAStatement P :=
  qaStatement_WMgP P (fun γ => cm3Q _ γ) (fun γ _ => cellInv_cm3Q _ γ) ι hK ha hj hl hr hops window h

/-- **The `geo` field of `TopInputsGPg` from the M12 theorem**: `QRGC.geoOpenRg_F3g_gc` at `G := geoIP` matches the
field verbatim (`Ld := ledSpg`); the remaining inputs are exactly its five hypotheses. -/
theorem geoField_of_gc {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) (sp : ℕ → ℝ) (hP : QRCLP.CompPrimFlipS)
    (hs : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QRM12ZL.CollarStripPt Crec P QUConst.qStar (T3g Crec P QUConst.qStar).fp γ)
    (hS : ∀ γ (hγ : (F3g Crec P QUConst.qStar).InRange γ),
      AllRec (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
        (QRM11.SliceHomR (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ
          (geoIP (F3g Crec P QUConst.qStar) γ (ι γ)) (QUFin.Csg Crec hγ) 2))
    (hz : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QRM12N.ZoneRec (Crec := Crec) P QUConst.qStar γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)))
    (hR : ∀ γ (hγ : (F3g Crec P QUConst.qStar).InRange γ),
      QRM12N.RestRec (Crec := Crec) P QUConst.qStar γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
        (geoIP (F3g Crec P QUConst.qStar) γ (ι γ)) (QUFin.Csg Crec hγ) 2 (ledSpg Crec P γ) sp) :
    ∀ γ (hγ : (F3g Crec P QUConst.qStar).InRange γ),
      (GeoOpenRg Crec) P (geoIP (F3g Crec P QUConst.qStar) γ (ι γ)) hγ (ledSpg Crec P γ) :=
  fun γ hγ => QRGC.geoOpenRg_F3g_gc P _ hγ _ sp hP (hs γ hγ) (hS γ hγ) (hz γ hγ) (hR γ hγ)

/-- **The class field at `geoIP` from the chosen-witness leaves** (`QRYC.clsSlotsg_of_leavesC` with `pivSafeE_F3g`
replaced by `pivSafeEP_F3g_ι`: the pivot-safety leaf is DISCHARGED at `safeK⁺`). -/
theorem clsSlotsg_of_leavesCP {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
    (hγ : (F3g Crec P QUConst.qStar).InRange γ) (ι : T2Class → KRow → PX.FH.BirthRec → Prop)
    (h : ∃ KA p' zs ps, QRYC.ClsLeavesCg Crec P γ (geoIP (F3g Crec P QUConst.qStar) γ ι) KA p' zs ps) :
    QRYC.ClsSlotsg Crec P γ (geoIP (F3g Crec P QUConst.qStar) γ ι) := by
  obtain ⟨KA, p', zs, ps, hl⟩ := h
  have hK0 : 0 ≤ KA := le_trans (by rw [QUConst.cQneed_F3g]; norm_num) hl.ka
  exact ⟨_, QRYC.ySlotsR_of_leavesC hl.bud (gradePosR_F3g P QUConst.qStar hγ _)
    (clsCompleteW_ofEg hγ hK0 (QRYC.boxGdRU_F3g hγ hl.ka p')
      (pivSafeEP_F3g_ι ι hγ _ _ (prPaper KA p') hl.ka zs ps))
    hl.blk hl.dim hl.tags hl.dist⟩

end QR3P.Gen
