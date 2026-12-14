import imbrie.QPMR2
import imbrie.QPBXTCCert
import imbrie.QPT2CatDef

/-!
# QPMR2Cert · `QPBXTCCert.MeasStmt` proved (package MEASRUN-II)

`QPBXTCCert.cc T F γ L e n c d` is `toCert T F γ L (QuC e) (Qu e) c n d` (an `abbrev`), so `MeasStmt`
(at `bareData`) is the class-level theorem `QPMR2.keptRowsDR_meas_gen` at the record class
`recC … pv keep τ`. Neither `dom` nor `row` of `toCert` reads the certificate data `d`.
-/

set_option autoImplicit false

namespace QPMR2

open QPT2Cat QPBXTCCert

/-- **MEAS at every family with a Borel rule** and every `T2` with `ParBorel T2.fp`,
`T2.ϑ = T2.fp.ϑ`, at every cut and `γ`. -/
theorem measStmt_gen {F : QPRun.RuleFam} {γ : ℝ} {cut : QPBXTCStop.CutFam F γ} {T2 : T2Par}
    (hD : ∀ L, QPMR.DBorel (F.D L)) (hPar : QPMR.ParBorel T2.fp) (hϑ : T2.ϑ = T2.fp.ϑ) :
    MeasStmt F γ cut T2 := by
  intro L ω j i t _ pv τ _ _ keep
  exact keptRowsDR_meas_gen T2 F γ L _ _ hD hPar hϑ _ _

/-- **MEAS at `F3 P q`, `T3 P q`** (any `q` with `ParBorel q.par1`, any cut, any `γ`). -/
theorem measStmt_q (P : ImbrieModel.DisorderLaw) (q : QXFinal3.Par) (hPar : QPMR.ParBorel q.par1)
    (γ : ℝ) (cut : QPBXTCStop.CutFam (QXFinal3.F3 P q) γ) :
    MeasStmt (QXFinal3.F3 P q) γ cut (QXFinal3.T3 P q) :=
  measStmt_gen (QPMR.dBorel_F3 P q) hPar rfl

/-- **The headline: `MeasStmt` at `F3 P qStar`, `cutYO`, `T3 P qStar`**, the hypothesis `hM` of
`QPBXTCCert.selCert_F3O`, for every `γ` (range not needed). -/
theorem measStmt_F3O (P : ImbrieModel.DisorderLaw) (γ : ℝ) :
    MeasStmt (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) :=
  measStmt_q P QUConst.qStar QPMRStar.parBorel_qStar γ _

end QPMR2
