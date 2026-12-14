import imbrie.QPMRFinal
import imbrie.QUConst

/-!
# QPMRStar · the field measurability of MEASRUN at the explicit parameter record `qStar`
-/

namespace QPMRStar

/-- **`ParBorel` holds at `qStar`**: `par1 = QPConstEx.fpT`, whose `ψ` and `ϑ` are Borel
(`QUGaugeMeas.fpT_borel`). -/
theorem parBorel_qStar : QPMR.ParBorel QUConst.qStar.par1 :=
  ⟨QUGaugeMeas.fpT_borel.2.1, QUGaugeMeas.fpT_borel.2.2⟩

/-- **Field measurability at `qStar`**, for every law. -/
theorem meas_qStar (P : ImbrieModel.DisorderLaw) :
    ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      QXFinal3.Meas'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ :=
  QPMRFinal.meas_field P QUConst.qStar parBorel_qStar

/-- **The joint statement at `qStar`**: all listed conditions on `q` hold, and field
measurability holds. -/
theorem condQ_and_meas_qStar (P : ImbrieModel.DisorderLaw) :
    QUConst.CondQ P QUConst.qStar ∧
      ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
        QXFinal3.Meas'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ :=
  ⟨QUConst.condQ_qStar P, meas_qStar P⟩

end QPMRStar

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPMRStar
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem meas_qStarg (P : ImbrieModel.DisorderLaw) :
    ∀ γ, (QXFinal3.F3g Crec P QUConst.qStar).InRange γ →
      QXFinal3.Meas'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ :=
  (QPMRFinal.meas_fieldg (Crec := Crec)) P QUConst.qStar parBorel_qStar

end QPMRStar
