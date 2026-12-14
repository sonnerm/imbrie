import imbrie.QFGeoZQTop
import imbrie.QFGeoJ5OpTop
import imbrie.QFGeoGOneTop
import imbrie.QFGeoAsgStmt
import imbrie.QFGeoConsTop
import imbrie.QFGeoConsHom
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCStopRule
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QRM11L
import imbrie.QRM12N
import imbrie.QRM12N2
import imbrie.QUO2aRun

/-! # QFGeoAuditR1 · geo, QA workflow round 1: the Fable lead's audit compositions

Log: `imbrie/QF_GEO_log_r1F.md`. New file; no existing file edited.

The round-1 workers proved the pieces of the `GapQ`-restricted locality chain separately, each with the other
pieces as hypotheses. This file composes them, so that the consumer's acceptance is a Lean fact and no hidden
hypothesis can sit between the pieces:

* `allRec_birthLocOwnRQ_F3g_of_asg`, `allRec_birthLocHomRQ_F3g_of_asg`: the restricted locality
  leaves at every record class of `F3g`, from `LegalRunHyp`, `T.fp.ϑ = T.ϑ` and the ONE open leaf `QRLE.HLFGuardAsgStmt` (gate half and operator half discharged);
* `allRec_birthLocOwnRQ_F3g_of_t2s`, `allRec_birthLocHomRQ_F3g_of_t2s`: the same at `T3g`, from `InRange γ` and the
  class step `QULt.ClsStepB (T3g) (F3g) γ 0 4000` (the `t2s` field of the top) alone;
* `geoOpenRg_F3g_of_t2s`: the top's `geo` statement from `CollarStripPt`, `ClsStepB … 0 4000`, `RestRec`:
  the input `AllRec BirthLocOwnR` of `QRGLScl.geoOpenRg_F3g_loc` is discharged modulo the `t2s` field;
* `homOwnStmt'_F3g_of_t2s`: `QRLE.HomOwnStmt'` at a record-class-shaped datum from the re-frozen (a)
  `QFGeoFrz.HomGaugeStmtQ` and `BirthLocHomRQ`, links discharged at `F3g`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX QUO2aRun

namespace QFGeoAuditR1
open QPBXTCCertP QPBXTCCert QPT2Cat QPBXTC QPBXTCStop QRM11L QRM12N

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-! ## 1. The restricted locality leaves from the one open leaf `HLFGuardAsgStmt` -/

/-- The operator half with the gate half discharged. -/
theorem allRec_hlfZoneJ5PassGD_F3g_of_asg (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ)
    (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ} (cut : CutFam (QXFinal3.F3g Crec P q) γ) {C' : _}
    {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp ((QXFinal3.F3g Crec P q).P γ) (QXFinal3.F3g Crec P q).par
      ((QXFinal3.F3g Crec P q).n γ) C' θ0 β' Kc) (hfp : T.fp.ϑ = T.ϑ)
    (ha : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QRLE.HLFGuardAsgStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c) :
    AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QFGeoFrz.HLFZoneJ5PassGDStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c :=
  QFGeoJ5OpTop.allRec_hlfZoneJ5PassGD_F3g T G C dstar P q cut hL hfp
    (QFGeoGOneTop.allRec_hlfGateOneQ_F3g T G C dstar P q cut hL) ha

/-- **`BirthLocHomRQ` at every record class of `F3g`** from `HLFGuardAsgStmt` alone. -/
theorem allRec_birthLocHomRQ_F3g_of_asg (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ)
    (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ} (cut : CutFam (QXFinal3.F3g Crec P q) γ) {C' : _}
    {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp ((QXFinal3.F3g Crec P q).P γ) (QXFinal3.F3g Crec P q).par
      ((QXFinal3.F3g Crec P q).n γ) C' θ0 β' Kc) (hfp : T.fp.ϑ = T.ϑ)
    (ha : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QRLE.HLFGuardAsgStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c) :
    AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QFGeoFrz.BirthLocHomRQ T (QXFinal3.F3g Crec P q) γ G C dstar L e n c :=
  QFGeoZQTop.allRec_birthLocHomRQ_F3g T G C dstar P q cut hL hfp
    (allRec_hlfZoneJ5PassGD_F3g_of_asg T G C dstar P q cut hL hfp ha)
    (QFGeoGOneTop.allRec_hlfGateOneQ_F3g T G C dstar P q cut hL) ha

/-- **`BirthLocOwnRQ` at every record class of `F3g`** from `HLFGuardAsgStmt` alone. -/
theorem allRec_birthLocOwnRQ_F3g_of_asg (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ)
    (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ} (cut : CutFam (QXFinal3.F3g Crec P q) γ) {C' : _}
    {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp ((QXFinal3.F3g Crec P q).P γ) (QXFinal3.F3g Crec P q).par
      ((QXFinal3.F3g Crec P q).n γ) C' θ0 β' Kc) (hfp : T.fp.ϑ = T.ϑ)
    (ha : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QRLE.HLFGuardAsgStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c) :
    AllRec (QXFinal3.F3g Crec P q) γ cut (QFGeoFrz.BirthLocOwnRQ T (QXFinal3.F3g Crec P q) γ G C dstar) :=
  QFGeoZQTop.allRec_birthLocOwnRQ_F3g T G C dstar P q cut hL hfp
    (allRec_hlfZoneJ5PassGD_F3g_of_asg T G C dstar P q cut hL hfp ha)
    (QFGeoGOneTop.allRec_hlfGateOneQ_F3g T G C dstar P q cut hL) ha

/-! ## 2. The same from the class step `ClsStepB … 0 4000` (the `t2s` field), at `T3g` -/

/-- **`BirthLocOwnRQ` at every record class of `F3g` from the `t2s` field.** -/
theorem allRec_birthLocOwnRQ_F3g_of_t2s (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (P : DisorderLaw)
    (q : QXFinal3.Par) {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (cut : CutFam (QXFinal3.F3g Crec P q) γ)
    (hl : QULt.ClsStepB (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ 0 4000) :
    AllRec (QXFinal3.F3g Crec P q) γ cut
      (QFGeoFrz.BirthLocOwnRQ (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ G C dstar) :=
  allRec_birthLocOwnRQ_F3g_of_asg (QXFinal3.T3g Crec P q) G C dstar P q cut
    (QXFinal.legal_X P.densityBound hγ) rfl
    (QFGeoAsgStmt.allRec_hlfGuardAsg_F3g_of_t2s G C dstar P q hγ cut hl)

/-- **`BirthLocHomRQ` at every record class of `F3g` from the `t2s` field.** -/
theorem allRec_birthLocHomRQ_F3g_of_t2s (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (P : DisorderLaw)
    (q : QXFinal3.Par) {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (cut : CutFam (QXFinal3.F3g Crec P q) γ)
    (hl : QULt.ClsStepB (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ 0 4000) :
    AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QFGeoFrz.BirthLocHomRQ (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ G C dstar
        L e n c :=
  allRec_birthLocHomRQ_F3g_of_asg (QXFinal3.T3g Crec P q) G C dstar P q cut
    (QXFinal.legal_X P.densityBound hγ) rfl
    (QFGeoAsgStmt.allRec_hlfGuardAsg_F3g_of_t2s G C dstar P q hγ cut hl)

/-! ## 3. The consumer: the top's `geo` statement -/

/-- **The `geo` statement from `CollarStripPt`, the class step `ClsStepB … 0 4000` (the top's `t2s` field) and
`RestRec`.** The input `AllRec BirthLocOwnR` of `QRGLScl.geoOpenRg_F3g_loc` is gone. -/
theorem geoOpenRg_F3g_of_t2s (P : DisorderLaw) (G : DRGeoP) {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) (Ld : QPGeoFz.Ledg) (sp : ℕ → ℝ)
    (hs : QRM12ZL.CollarStripPt Crec P QUConst.qStar (QXFinal3.T3g Crec P QUConst.qStar).fp γ)
    (hl : QULt.ClsStepB (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ 0 4000)
    (hR : QRM12N.RestRec P QUConst.qStar γ (QPBXTCLink.cutYO (QXFinal3.F3g Crec P QUConst.qStar) γ (2 / 3)) G
      (QUFin.Csg Crec hγ) 2 Ld sp) :
    QPSpine.GeoOpenRg Crec P G hγ Ld :=
  QFGeoConsTop.geoOpenRg_F3g_locQ' P G hγ Ld sp hs
    (allRec_birthLocOwnRQ_F3g_of_t2s G (QUFin.Csg Crec hγ) 2 P QUConst.qStar hγ _ hl) hR

/-! ## 4. The consumer of the re-frozen (a): `HomOwnStmt'` at `F3g`, links discharged -/

/-- **`HomOwnStmt'` at `T3g`/`F3g`** from the re-frozen (a) `HomGaugeStmtQ` and `BirthLocHomRQ` (both at one
class), the rule's `Canon`/`DScale`, an admissible plan and (TC): the two `GapQ` links and `RunScl` are the
proved ones. -/
theorem homOwnStmt'_F3g_of_Q (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ} {sp : ℕ → ℝ} {L : ℕ} {e : CD.Key}
    {n : ℕ} {c : T2Class} {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}
    (hA : QFGeoFrz.HomGaugeStmtQ (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ sp G C dstar L e n c)
    (hL : QFGeoFrz.BirthLocHomRQ (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ G C dstar L e n c)
    (hCan : QPGauge.Canon ((QXFinal3.F3g Crec P q).D L)) (hDs : DScale ((QXFinal3.F3g Crec P q).D L))
    {Pl : Plan (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ L e n c C dstar} (hP : AdmP G Pl)
    {v : Fin c.rows.length}
    (htc : ∀ x ∈ QPGateL.domRGap (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ L e c,
      ∀ j < (c.rows.get v).t,
        QRD7.TabCanonG (rowC (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ sp L e c (c.rows.get v))
          (modeOf (rowC (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ sp L e c (c.rows.get v)).tst) x j)
    (bv : PX.FH.BirthRec) :
    QRLE.HomOwnStmt' (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ sp G Pl v bv :=
  QFGeoConsHom.homOwnStmt'_of_Q hA hL (QRGLScl.runScl_F3g' P q γ) (QFGeoConsLink.gapQDom_F3g P q γ)
    (QFGeoConsLink.gapQScl_F3g P q γ) hCan hDs hP htc bv

end QFGeoAuditR1
