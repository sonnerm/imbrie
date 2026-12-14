import imbrie.QPMRTsum
import imbrie.QPMRPV
import imbrie.QPMRBirthOp
import imbrie.QPMRStep
import imbrie.QPMRCPass
import imbrie.QPMRPrimD
import imbrie.QPMRPrimA
import imbrie.QPMRGate
import imbrie.QPMRGapOK
import imbrie.QPMRPrin
import imbrie.QPMRStart

/-!
# QPMRFinal · package MEASRUN closed: the field `meas` of `QXFinal3.Remaining3`

All eleven frozen statements of `QPMR` are proved (`MEAS_workorder.md`), so `QPMR.Pieces` holds
for every family; with `QPMR.runMeasT_of_pieces` this gives `RunMeasT`, and at FIN3 the field `meas`
under the one named hypothesis `ParBorel q.par1` (`ψ`, `ϑ` Borel; `par1` is a free field).
-/

set_option autoImplicit false

namespace QPMRFinal

/-- **All statements of package MEASRUN**, at every family. -/
theorem pieces (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) : QPMR.Pieces F par' γ where
  tsum := QPMRTsum.tsum
  pv := QPMRPV.pv
  birthOp := QPMRBirthOp.birthOp
  step := QPMRStep.step
  cpass := QPMRCPass.cpass
  primD := QPMRPrimD.primD F par' γ
  primA := QPMRPrimA.primA F par' γ
  gate := QPMRGate.gate F par' γ
  gapOK := QPMRGapOK.gapOK F par' γ
  prin := QPMRPrin.prin F γ
  start := QPMRStart.start F γ

/-- **`RunMeasT` for every family** with Borel `ψ`, `ϑ` and a Borel rule. -/
theorem runMeasT (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (hPar : QPMR.ParBorel par')
    (hD : ∀ L, QPMR.DBorel (F.D L)) : QPDFullMeas.RunMeasT F par' γ :=
  QPMR.runMeasT_of_pieces (pieces F par' γ) hPar hD

/-- **The field `meas` of `QXFinal3.Remaining3`**, given `ParBorel q.par1`. -/
theorem meas_field (P : ImbrieModel.DisorderLaw) (q : QXFinal3.Par) (hPar : QPMR.ParBorel q.par1) :
    ∀ γ, (QXFinal3.F3 P q).InRange γ → QXFinal3.Meas'' (QXFinal3.F3 P q) q.par1 γ :=
  QPMR.meas_field_of_pieces P q (fun γ _ => pieces _ _ γ) hPar

end QPMRFinal

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPMRFinal
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem meas_fieldg (P : ImbrieModel.DisorderLaw) (q : QXFinal3.Par) (hPar : QPMR.ParBorel q.par1) :
    ∀ γ, (QXFinal3.F3g Crec P q).InRange γ → QXFinal3.Meas'' (QXFinal3.F3g Crec P q) q.par1 γ :=
  QPMR.meas_field_of_piecesg P q (fun γ _ => pieces _ _ γ) hPar

end QPMRFinal
