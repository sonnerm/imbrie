import imbrie.QPCodexLedgerF3
import imbrie.QPMergeTop
import imbrie.QPRun
import imbrie.QXFinal3
import imbrie.QPBXTCLinkF3
import imbrie.QPBXEncGRun
import imbrie.QPBXEncGNowB
import imbrie.QPBXTCCertPL
import imbrie.QPMergeBX
import imbrie.QPT2CatCode
import imbrie.QPSpineSel

/-! # The QPSpine assembly with M13 discharged

This version uses the same class, run and geometry inputs as the earlier
`QPSpine.qaStatement_spineI` in attic file `QPSpineTop.lean`. It takes the ledger closure from
`QPCodex.ledgOK_sp` instead of assuming a numerical upper bound on `CresT`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QXFinal3 QPSpine
open QPBXTCLink QPBXEncGRun QPBXEncGNowB QPBXTCCertP QPMerge QPT2Cat

namespace QPCodex

/-- The conditional spine with `hC4a` removed. The other run, geometry and
Type I inputs are those of the earlier `QPSpine.qaStatement_spineI` in
attic file `QPSpineTop.lean`. -/
theorem qaStatement_spineI (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    {Kc Kf Kw : ℝ} (hKc : Kc ≤ 19245 / 8) (hKf : Kf ≤ 49849 / 2) (hKw : Kw ≤ 35000)
    (hCS : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ConjSum2Stmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kc)
    (hBR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      BitsRunGStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      LabRunAllF2 (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) Kw)
    (hCls : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ClsInputsW P γ (geoI (F3 P QUConst.qStar) γ (ι γ)))
    (hI : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
        (geoI (F3 P QUConst.qStar) γ (ι γ)))
    (hGeo : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ),
      GeoOpenR P (geoI (F3 P QUConst.qStar) γ (ι γ)) hγ (ledSp P γ))
    (hD : QPGateC.DanFieldsQ P) : QAStatement P := by
  obtain ⟨hO, hB, hW⟩ := (QUConst.condQ_qStar P).flow_eq
  refine QPMerge.qaStatement_merge_q P QUConst.qStar (QUConst.condQ_qStar P).S_pos
    QPMRStar.parBorel_qStar (QUConst.condQ_qStar P).flow_nonneg (QUConst.condQ_qStar P).asm_row
    ?_ ?_ ?_ hCS hBR hLR
    (fun γ hγ => selCertG_spineI P hγ (ι γ) (QPCodex.ledgOK_sp P hγ) (hCls γ hγ) (hI γ hγ) (hGeo γ hγ))
    (QPMerge.danFieldsAt_qStar hD)
  · rw [hO]; linarith
  · rw [hB]; linarith
  · rw [hW]; linarith

/-- The frozen geometry with the numerical ledger condition proved on the F3 range. -/
theorem qaStatement_spine (P : DisorderLaw) {Kc Kf Kw : ℝ}
    (hKc : Kc ≤ 19245 / 8) (hKf : Kf ≤ 49849 / 2) (hKw : Kw ≤ 35000)
    (hCS : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ConjSum2Stmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kc)
    (hBR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      BitsRunGStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      LabRunAllF2 (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) Kw)
    (hCls : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ClsInputsW P γ (geoSp (F3 P QUConst.qStar) γ))
    (hI : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
        (geoSp (F3 P QUConst.qStar) γ))
    (hGeo : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ),
      GeoOpenR P (geoSp (F3 P QUConst.qStar) γ) hγ (ledSp P γ))
    (hD : QPGateC.DanFieldsQ P) : ImbrieModel.QAStatement P :=
  QPCodex.qaStatement_spineI P (fun γ => inertSp (F3 P QUConst.qStar) γ)
    hKc hKf hKw hCS hBR hLR hCls hI hGeo hD

/-- The same reduction with the QC form of the later-clock hypotheses. -/
theorem qaStatement_spineQC (P : DisorderLaw) {Kc Kf Kw : ℝ}
    (hKc : Kc ≤ 19245 / 8) (hKf : Kf ≤ 49849 / 2) (hKw : Kw ≤ 35000)
    (hCS : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ConjSum2Stmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kc)
    (hBR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      BitsRunGStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      LabRunAllF2 (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) Kw)
    (hCls : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ClsInputsW P γ (geoSp (F3 P QUConst.qStar) γ))
    (hI : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
        (geoSp (F3 P QUConst.qStar) γ))
    (hGeo : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ),
      GeoOpenR P (geoSp (F3 P QUConst.qStar) γ) hγ (ledSp P γ))
    (hD : DanFieldsQC P) : ImbrieModel.QAStatement P :=
  QPCodex.qaStatement_spine P hKc hKf hKw hCS hBR hLR hCls hI hGeo (danFieldsQ_of_QC hD)

end QPCodex
