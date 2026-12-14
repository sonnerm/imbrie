import imbrie.QRLEFactsClos
import imbrie.QRLEFactsNear
import imbrie.QRLEFactsGuard
import imbrie.QRLEFactsReg
import imbrie.QRLEFactsHerm
import imbrie.QRLEFactsSplit
import imbrie.QRLEFactsRq
import imbrie.QRLEFactsGLen
import imbrie.QRLEFactsZoneArith
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCStopRule
import imbrie.QPT2CatDef

/-! # QRLEFactsTop · `BirthLocOwnR` at `F3g` from the two open leaves (log `QR_HLF2_log.md`)

Every per-fact leaf of `HomLocFacts` except ZONE and the one-sample assignment clause of GUARD is a theorem at
`F3g` from `FC.LegalRunHyp` (and `T.fp.ϑ = T.ϑ`, which is `rfl` at `T3g`). Remaining hypotheses:
`AllRec … HLFZoneStmt` and `AllRec … HLFGuardAsgStmt`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QRLE
open QPBXTCCertP QPT2Cat QPBXTCStop

section Top
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **The per-fact bundle at every record class of `F3g`**, from ZONE and GUARD's assignment clause. -/
theorem allRec_hlfFacts_F3g (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (P : DisorderLaw)
    (q : QXFinal3.Par) {γ : ℝ} (cut : CutFam (QXFinal3.F3g Crec P q) γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp ((QXFinal3.F3g Crec P q).P γ) (QXFinal3.F3g Crec P q).par
      ((QXFinal3.F3g Crec P q).n γ) C' θ0 β' Kc) (hfp : T.fp.ϑ = T.ϑ)
    (hz : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => HLFZoneStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c)
    (ha : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => HLFGuardAsgStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c) :
    AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => HLFFacts T (QXFinal3.F3g Crec P q) γ G C dstar L e n c := by
  intro L ω j i t hcap pv τ hτ hne keep
  exact hlfFacts_of (hz L ω j i t hcap pv τ hτ hne keep)
    (allRec_hlfClos_F3g (T := T) (G := G) (C := C) (dstar := dstar) P q cut hL L ω j i t hcap pv τ hτ hne keep)
    (allRec_hlfNear_F3g T G C dstar P q cut hL L ω j i t hcap pv τ hτ hne keep)
    (allRec_hlfInter T G C dstar cut hL hfp L ω j i t hcap pv τ hτ hne keep)
    (allRec_hlfGuard_of_asg T G C dstar cut hL hfp ha L ω j i t hcap pv τ hτ hne keep)
    (allRec_hlfReg T G C dstar cut hL L ω j i t hcap pv τ hτ hne keep)
    (allRec_hlfHerm T G C dstar cut L ω j i t hcap pv τ hτ hne keep)
    (allRec_hlfSplit T G C dstar cut hL L ω j i t hcap pv τ hτ hne keep)
    (allRec_hlfBox T G C dstar cut hL (boxArith_F3g P q γ) L ω j i t hcap pv τ hτ hne keep)
    (allRec_hlfRq_F3g T G C dstar P q cut hL L ω j i t hcap pv τ hτ hne keep)
    (allRec_hlfRad_closed_g T G C dstar P q cut hL L ω j i t hcap pv τ hτ hne keep)
    (allRec_hlfA0 T G C dstar cut hL L ω j i t hcap pv τ hτ hne keep)

/-- **`BirthLocOwnR` at every record class of `F3g`** from ZONE and GUARD's assignment clause. -/
theorem allRec_birthLocOwnR_F3g (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (P : DisorderLaw)
    (q : QXFinal3.Par) {γ : ℝ} (cut : CutFam (QXFinal3.F3g Crec P q) γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp ((QXFinal3.F3g Crec P q).P γ) (QXFinal3.F3g Crec P q).par
      ((QXFinal3.F3g Crec P q).n γ) C' θ0 β' Kc) (hfp : T.fp.ϑ = T.ϑ)
    (hz : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => HLFZoneStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c)
    (ha : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => HLFGuardAsgStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c) :
    AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QRM11L.BirthLocOwnR T (QXFinal3.F3g Crec P q) γ G C dstar L e n c :=
  allRec_birthLocOwnR_of_facts (allRec_hlfFacts_F3g T G C dstar P q cut hL hfp hz ha)

end Top

end QRLE
