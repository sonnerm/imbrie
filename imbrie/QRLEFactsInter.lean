import imbrie.QRLEFacts
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCert
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXTCStopRule

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT1Def

namespace QRLE
open QPBXTCCertP QPBXTCCert QPT2Cat QPT2Cover QPT2Code QPBXTCStop

/-- `WT` and `wpar` coincide when `T.fp.ϑ = T.ϑ`. -/
theorem WT_eq_wpar (T : T2Par) (F : RuleFam) (γ : ℝ) (ω : Disorder) (hfp : T.fp.ϑ = T.ϑ) :
    WT F T.fp γ ω = QPT2Cat.wpar T F γ ω := by
  unfold WT QPT2Cat.wpar QPRun.RuleFam.Pr
  rw [hfp]

/-- **`HLFInterStmt` at every record class.** -/
theorem allRec_hlfInter (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) {F : RuleFam} {γ : ℝ}
    (cut : CutFam F γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C' θ0 β' Kc) (hfp : T.fp.ϑ = T.ϑ) :
    AllRec F γ cut fun L e n c => HLFInterStmt T F γ G C dstar L e n c := by
  intro L ω j i t hcap pv τ hτ hne keep P _ v bv _ b _ _ _ ω' k _
  have eH : (recC F γ L ω j i pv keep τ).hist = locHist F γ L ω j (key F γ ω L j i) :=
    QUBxRowsRef.recSt_hist F γ L ω j i _
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hcap.1 L j
  have h := QULt.interC2 (T := T) hL hA (QIv (key F γ ω L j i)) (L := L) ω'
    (maskFn (Qu (key F γ ω L j i)) (recC F γ L ω j i pv keep τ)) k
  have e1 : zS T F γ L (key F γ ω L j i) (recC F γ L ω j i pv keep τ) ω' k =
      FC.wPassC T.fp (WT F T.fp γ ω') (FC.wRunC T.fp (WT F T.fp γ ω') (F.D L) ω' 0
        (FC.fstartY (WT F T.fp γ ω').P (F.n γ)
          (maskFn (Qu (key F γ ω L j i)) (recC F γ L ω j i pv keep τ)) ω' 0 L (F.plus L))
        I1Geom.reg0 (recC F γ L ω j i pv keep τ).hist k) := by
    rw [zS, zst_mSide]; rfl
  rw [e1, WT_eq_wpar T F γ ω' hfp, eH]
  exact h

end QRLE
