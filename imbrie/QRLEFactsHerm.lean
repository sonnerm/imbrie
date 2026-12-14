import imbrie.QRLEFacts
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCStopRule
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel QPRun QPT1Def

namespace QRLE
open QPBXTCCertP QPT2Cat QPBXTCStop

/-- The start of the class run is Hermitian (`QUSup.herm_startStYm`). -/
theorem hermSt_startD (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) (ω : Disorder) :
    I1WHerm.HermSt (QRM11L.startD T F γ L e c ω).st :=
  QUSup.herm_startStYm (WT F T.fp γ ω).P (F.n γ) (maskFn (Qu e) c) ω 0 L (F.plus L)

/-- **HERM at every class** (no hypothesis). -/
theorem hlfHerm (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (F : RuleFam) (γ : ℝ)
    (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) : HLFHermStmt T F γ G C dstar L e n c := by
  intro P _ v bv _ b _ _ _ ω j _ a _
  have h : I1WHerm.HermSt (rS T F γ L e c ω j).Y.st := by
    rw [show rS T F γ L e c ω j = QRM11L.runD T F γ L e c ω j from run_mSide T F γ L e c ω j]
    exact (QUDRBirth.hermSt_wRunC (hermSt_startD T F γ L e c ω) j).1
  exact (h.atom a)

/-- **HERM at every record class.** -/
theorem allRec_hlfHerm (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) {F : RuleFam} {γ : ℝ}
    (cut : CutFam F γ) :
    AllRec F γ cut fun L e n c => HLFHermStmt T F γ G C dstar L e n c := by
  intro L ω j i t _ pv τ _ _ keep
  exact hlfHerm T G C dstar F γ _ _ _ _

end QRLE
