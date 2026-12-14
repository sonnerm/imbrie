import imbrie.QRLEScl
import imbrie.QPS8Bad
import imbrie.QRGLScl
import imbrie.QPFRowPend

/-! # QRLESclF · the eighth `RunScl` statement, proved

Log: `imbrie/QR_LE_log.md` §5. New file. `QRLE.SclFiltStmt` from `QPS8.bad_riso` (`Bad` is roster data) and the
renaming into a zeroed state (`QPS8.isoSetPend`): a renaming with values scaled by `t` stays one after `zeroBad`
(a zeroed record goes to a zeroed record, `0 = t • 0`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP

namespace QRLE
open QRGLScl QPFRowPend

/-- **FILT (the eighth `RunScl` statement).** -/
theorem sclFilt : SclFiltStmt := by
  intro L P P' t _ hP bs Y Y' ⟨e, hv⟩
  have hb : P'.b = P.b := by rw [← hP]; rfl
  refine ⟨⟨e.ea, e.eo, e.ep, e.eg, e.view⟩, ⟨hv.atom, hv.ord, fun q => ?_, hv.gate, hv.U⟩⟩
  show (if Bad P' Y' bs (e.ep q) then (0 : MBL.Op L) else (Y'.st.pend.entry (e.ep q)).op) =
    (t : ℂ) • (if Bad P Y bs q then (0 : MBL.Op L) else (Y.st.pend.entry q).op)
  by_cases h : Bad P Y bs q
  · simp only [(QPS8.bad_riso hb e bs q).2 h, h, ↓reduceIte, smul_zero]
  · simp only [mt (QPS8.bad_riso hb e bs q).1 h, h, ↓reduceIte]
    exact hv.pend q

end QRLE
