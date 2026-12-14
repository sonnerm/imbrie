import imbrie.QRLEFactsLeft
import imbrie.QRLEFactsPad
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCStopRule
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun

namespace QRLE
open QPBXTCCertP QPBXTCCert QPT2Cat QPT2Cover QPT2Code QPBXTCStop

/-- **GUARDLEN at every record class**: the births of the restricted admissible history have
`|S| ≤ gG a_{k+1} = gk k` (`QPBX.rec_facts`). -/
theorem allRec_hlfGuardLen (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) {F : RuleFam} {γ : ℝ}
    (cut : CutFam F γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C' θ0 β' Kc) :
    AllRec F γ cut fun L e n c => HLFGuardLenStmt T F γ G C dstar L e n c := by
  intro L ω j i t hcap pv τ hτ hne keep P _ v bv _ b _ _ _ j' _ q hq _
  have eH : (recC F γ L ω j i pv keep τ).hist = locHist F γ L ω j (key F γ ω L j i) :=
    QUBxRowsRef.recSt_hist F γ L ω j i _
  rw [eH] at hq
  obtain ⟨β, hβ, hk, rfl⟩ := I1TAdm.mem_birthsAt.mp hq
  subst hk
  exact (QPBX.rec_facts hL hcap.1 L j (key F γ ω L j i) β hβ).2.2.2.2

/-- **RAD at every record class of `F3g`**. -/
theorem allRec_hlfRad_closed_g {Crec : QRPC.ConstRec} (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts)
    (dstar : ℝ) (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ} (cut : CutFam (QXFinal3.F3g Crec P q) γ)
    {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp ((QXFinal3.F3g Crec P q).P γ) (QXFinal3.F3g Crec P q).par
      ((QXFinal3.F3g Crec P q).n γ) C' θ0 β' Kc) :
    AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => HLFRadStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c :=
  allRec_hlfRad T G C dstar cut hL (padArith_F3g P q γ) (allRec_hlfGuardLen T G C dstar cut hL)

end QRLE
