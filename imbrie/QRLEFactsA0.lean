import imbrie.QRLEFacts

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QRLE

/-- **`HLFA0Stmt` at every record class**, from admissibility of the actual history (`QPBX.adm_rHY`). -/
theorem allRec_hlfA0 (T : QPT2Cat.T2Par) (G : QPBXTCCertP.DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) {F : QPRun.RuleFam} {γ : ℝ}
    (cut : QPBXTCStop.CutFam F γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C' θ0 β' Kc) :
    QPBXTCCertP.AllRec F γ cut fun L e n c => HLFA0Stmt T F γ G C dstar L e n c := by
  intro L ω j i t hcap pv τ hτ hne keep P _ v bv _ b _ _ _ r hr
  have eH : (QPBXTCCert.recC F γ L ω j i pv keep τ).hist = QPT2Code.locHist F γ L ω j (QPT2Cover.key F γ ω L j i) :=
    QUBxRowsRef.recSt_hist F γ L ω j i _
  rw [eH] at hr
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hcap.1 L j
  have hm := List.mem_of_mem_filter hr
  exact ⟨(hA.recs r hm).CB, (hA.recs r hm).BS⟩

end QRLE
