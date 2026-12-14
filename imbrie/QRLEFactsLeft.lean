import imbrie.QRLEFactsRadPf
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCStopRule
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPT2Cover
import imbrie.QRLEFactsA0

/-! # QRLEFactsLeft · GUARDLEFT holds at every record class (log: `QR_HLFLEFT_log.md`)

The history of a record class is the restricted history `Hist.restrict (QIv key)`, so every birth `b` has
`b.S.Meets (QIv key)`, i.e. `b.S.hi ≥ lo key + 1 ≥ 0` (`key_lo_ge`). No `LegalRunHyp`, no `F3`: any `RuleFam`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun

namespace QRLE
open QPT2Cat QPT2Cover QPT2Code QPBXTCStop QPBXTCCertP QPBXTCCert

/-- **GUARDLEFT at every record class.** -/
theorem allRec_hlfGuardLeft (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) {F : RuleFam} {γ : ℝ}
    (cut : CutFam F γ) :
    AllRec F γ cut fun L e n c => HLFGuardLeftStmt T F γ G C dstar L e n c := by
  intro L ω j i t hcap pv τ hτ hne keep P _ v bv _ b hb _ _
  have eH : (recC F γ L ω j i pv keep τ).hist = locHist F γ L ω j (key F γ ω L j i) :=
    QUBxRowsRef.recSt_hist F γ L ω j i _
  rw [eH] at hb
  have hm := (List.mem_filter.mp hb).2
  have hm' : b.S.Meets (QIv (key F γ ω L j i)) := by simpa using hm
  have hlo := QULeftMech.key_lo_ge F γ ω L j i
  have h2 : (QIv (key F γ ω L j i)).lo = CD.lo (key F γ ω L j i) + 1 := rfl
  have h1 : (QIv (key F γ ω L j i)).lo ≤ b.S.hi := hm'.2
  show 0 ≤ b.S.hi
  omega

/-- **RAD at every record class**, from GUARDLEN (hypothesis), `PadArith` (hypothesis), `LegalRunHyp`. -/
theorem allRec_hlfRad (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) {F : RuleFam} {γ : ℝ}
    (cut : CutFam F γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C' θ0 β' Kc) (hpad : PadArith F γ)
    (hlen : AllRec F γ cut fun L e n c => HLFGuardLenStmt T F γ G C dstar L e n c) :
    AllRec F γ cut fun L e n c => HLFRadStmt T F γ G C dstar L e n c := by
  intro L ω j i t hcap pv τ hτ hne keep
  exact hlfRad_of (hlen L ω j i t hcap pv τ hτ hne keep) hpad
    (allRec_hlfA0 T G C dstar cut hL L ω j i t hcap pv τ hτ hne keep)
    (allRec_hlfGuardLeft T G C dstar cut L ω j i t hcap pv τ hτ hne keep)

end QRLE
