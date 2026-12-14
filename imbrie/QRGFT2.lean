import imbrie.QRCLF
import imbrie.QXFinal3

/-! # QRGFT2 · the T2 side of option (e) at `F3g Crec`: `ClsStepF` from the collar strip of the filtered run

Log: `imbrie/QR_GF_log.md` §1.3. New file; nothing edited.

* **`clsStepF_of_strip_F3g`**: the residual `QPS6eIv.ClsStepF … γ 0 4000` of route (e) from the class strip of the
  GHOST-FILTERED class run, `QRCL.ClsStrip` (`= QRD3B.ClsStripG … QRD3B.flCf`, by `Iff.rfl`), with the class
  EdgeReads `QRCLF.clsEdgeReadsLow_F3g` (proved) and the leaves of `QRD3R` (proved). This is the exact twin of route
  (C)'s `QRCLF.clsStepB_stripg` (`ClsStripG … flId → ClsStepB`): the residual of (e) is the collar strip at the
  ghost filter instead of the identity filter, nothing else.
* `rqT2B_F3g_top`: Dan's windows at the top's constants (`QULt.rqT2B_F3g`). -/

set_option autoImplicit false

noncomputable section

namespace QRGF

open ImbrieModel QXFinal3

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`ClsStepF` (route (e)'s residual) from the class strip of the filtered run** (twin of
`QRCLF.clsStepB_stripg`). -/
theorem clsStepF_of_strip_F3g (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    (hs : QRCL.ClsStrip (T3g Crec P q) (F3g Crec P q) γ 0 4000) :
    QPS6eIv.ClsStepF (T3g Crec P q) (F3g Crec P q) γ 0 4000 :=
  QRCLP.clsStepF_far'g P q hγ (QRCLF.clsEdgeReadsLow_F3g P q hγ) hs

/-- Dan's windows at `r0 = 0`, `c_p = 4000` (proved, `QULt.rqT2B_F3g`). -/
theorem rqT2B_F3g_top (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) :
    QULt.RqT2B (T3g Crec P q) (F3g Crec P q) γ 0 4000 :=
  QULt.rqT2B_F3g P q hγ (by norm_num) le_rfl (by norm_num)

end QRGF
