import imbrie.QFGeoZQ
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCStopRule
import imbrie.QPT2CatDef

/-! # QFGeoZQTop · ZONE-Q, `BirthLocHomRQ`, `BirthLocOwnRQ` at every record class of `F3g` (geo-r1-zq)

New file; no existing file edited. Hypotheses (the open inputs): `LegalRunHyp`, `T.fp.ϑ = T.ϑ`, and at every
record class the operator half `QFGeoFrz.HLFZoneJ5PassGDStmt`, the gate half `QFGeoFrz.HLFGateOneQStmt`, and
`QRLE.HLFGuardAsgStmt`. The twelve other facts, ZONEMETA and ZONEARITH are the proved ones of
`QRLEFactsTop` / `QRLEFactsTopZ`.

Headlines: `allRec_hlfZoneQ_F3g`, `allRec_birthLocHomRQ_F3g`, `allRec_birthLocOwnRQ_F3g`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QFGeoZQTop
open QPBXTCCertP QPT2Cat QPBXTCStop I1RPVal

section Top
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **ZONE-Q at every record class of `F3g`**, from the operator half, the gate half and GUARD's assignment
clause (`QRLE.allRec_hlfZone_F3g` with the restriction `GapQ`). -/
theorem allRec_hlfZoneQ_F3g (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (P : DisorderLaw)
    (q : QXFinal3.Par) {γ : ℝ} (cut : CutFam (QXFinal3.F3g Crec P q) γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp ((QXFinal3.F3g Crec P q).P γ) (QXFinal3.F3g Crec P q).par
      ((QXFinal3.F3g Crec P q).n γ) C' θ0 β' Kc) (hfp : T.fp.ϑ = T.ϑ)
    (hO : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QFGeoFrz.HLFZoneJ5PassGDStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c)
    (hG : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QFGeoFrz.HLFGateOneQStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c)
    (ha : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QRLE.HLFGuardAsgStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c) :
    AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QFGeoFrz.HLFZoneQStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c := by
  intro L ω j i t hcap pv τ hτ hne keep
  have hz := QRLE.zoneArith_cw (QRLE.zoneArith_F3g (Crec := Crec) P q γ (d := 313) (by norm_num))
    (fun k => QUZi.cellB_le (QXFinal3.F3g Crec P q) k)
  exact QFGeoZQ.hlfZoneQ_of_halves T _ γ G C dstar L _ _ _ _ _ _ hz
    (QRLE.allRec_hlfZoneMeta_F3g T G C dstar P q cut hL hfp L ω j i t hcap pv τ hτ hne keep)
    (hO L ω j i t hcap pv τ hτ hne keep)
    (hG L ω j i t hcap pv τ hτ hne keep)
    (QRLE.allRec_hlfGuard_of_asg T G C dstar cut hL hfp ha L ω j i t hcap pv τ hτ hne keep)
    (QRLE.allRec_hlfGuardLeft T G C dstar cut L ω j i t hcap pv τ hτ hne keep)
    (QRLE.allRec_hlfGuardLenAll T G C dstar cut hL L ω j i t hcap pv τ hτ hne keep)

/-- **The per-fact bundle at gap-tested pairs, at every record class of `F3g`** (the twelve other facts as in
`QRLE.allRec_hlfFacts_F3g`, ZONE-Q and ROT-Q from the halves). -/
theorem allRec_hlfFactsQ_F3g (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (P : DisorderLaw)
    (q : QXFinal3.Par) {γ : ℝ} (cut : CutFam (QXFinal3.F3g Crec P q) γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp ((QXFinal3.F3g Crec P q).P γ) (QXFinal3.F3g Crec P q).par
      ((QXFinal3.F3g Crec P q).n γ) C' θ0 β' Kc) (hfp : T.fp.ϑ = T.ϑ)
    (hO : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QFGeoFrz.HLFZoneJ5PassGDStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c)
    (hG : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QFGeoFrz.HLFGateOneQStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c)
    (ha : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QRLE.HLFGuardAsgStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c) :
    AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QFGeoZQ.HLFFactsQ T (QXFinal3.F3g Crec P q) γ G C dstar L e n c := by
  have hzQ := allRec_hlfZoneQ_F3g T G C dstar P q cut hL hfp hO hG ha
  intro L ω j i t hcap pv τ hτ hne keep
  exact QFGeoZQ.hlfFactsQ_of (hzQ L ω j i t hcap pv τ hτ hne keep)
    (QRLE.allRec_hlfClos_F3g (T := T) (G := G) (C := C) (dstar := dstar) P q cut hL L ω j i t hcap pv τ hτ
      hne keep)
    (QRLE.allRec_hlfNear_F3g T G C dstar P q cut hL L ω j i t hcap pv τ hτ hne keep)
    (QRLE.allRec_hlfInter T G C dstar cut hL hfp L ω j i t hcap pv τ hτ hne keep)
    (QRLE.allRec_hlfGuard_of_asg T G C dstar cut hL hfp ha L ω j i t hcap pv τ hτ hne keep)
    (QRLE.allRec_hlfReg T G C dstar cut hL L ω j i t hcap pv τ hτ hne keep)
    (QRLE.allRec_hlfHerm T G C dstar cut L ω j i t hcap pv τ hτ hne keep)
    (QRLE.allRec_hlfSplit T G C dstar cut hL L ω j i t hcap pv τ hτ hne keep)
    (QRLE.allRec_hlfBox T G C dstar cut hL (QRLE.boxArith_F3g P q γ) L ω j i t hcap pv τ hτ hne keep)
    (QRLE.allRec_hlfRq_F3g T G C dstar P q cut hL L ω j i t hcap pv τ hτ hne keep)
    (QRLE.allRec_hlfRad_closed_g T G C dstar P q cut hL L ω j i t hcap pv τ hτ hne keep)
    (QRLE.allRec_hlfA0 T G C dstar cut hL L ω j i t hcap pv τ hτ hne keep)

/-- **HEADLINE: `BirthLocHomRQ` at every record class of `F3g`.** -/
theorem allRec_birthLocHomRQ_F3g (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (P : DisorderLaw)
    (q : QXFinal3.Par) {γ : ℝ} (cut : CutFam (QXFinal3.F3g Crec P q) γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp ((QXFinal3.F3g Crec P q).P γ) (QXFinal3.F3g Crec P q).par
      ((QXFinal3.F3g Crec P q).n γ) C' θ0 β' Kc) (hfp : T.fp.ϑ = T.ϑ)
    (hO : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QFGeoFrz.HLFZoneJ5PassGDStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c)
    (hG : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QFGeoFrz.HLFGateOneQStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c)
    (ha : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QRLE.HLFGuardAsgStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c) :
    AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QFGeoFrz.BirthLocHomRQ T (QXFinal3.F3g Crec P q) γ G C dstar L e n c :=
  QFGeoZQ.allRec_birthLocHomRQ_of_facts (allRec_hlfFactsQ_F3g T G C dstar P q cut hL hfp hO hG ha)

/-- **HEADLINE: `BirthLocOwnRQ` at every record class of `F3g`.** -/
theorem allRec_birthLocOwnRQ_F3g (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (P : DisorderLaw)
    (q : QXFinal3.Par) {γ : ℝ} (cut : CutFam (QXFinal3.F3g Crec P q) γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp ((QXFinal3.F3g Crec P q).P γ) (QXFinal3.F3g Crec P q).par
      ((QXFinal3.F3g Crec P q).n γ) C' θ0 β' Kc) (hfp : T.fp.ϑ = T.ϑ)
    (hO : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QFGeoFrz.HLFZoneJ5PassGDStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c)
    (hG : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QFGeoFrz.HLFGateOneQStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c)
    (ha : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QRLE.HLFGuardAsgStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c) :
    AllRec (QXFinal3.F3g Crec P q) γ cut
      (QFGeoFrz.BirthLocOwnRQ T (QXFinal3.F3g Crec P q) γ G C dstar) :=
  QFGeoZQ.allRec_birthLocOwnRQ_of_homRQ (allRec_birthLocHomRQ_F3g T G C dstar P q cut hL hfp hO hG ha)

end Top

end QFGeoZQTop
