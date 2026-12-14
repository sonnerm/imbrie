import imbrie.QPS8Dom
import imbrie.QPFRowII
import imbrie.QPMR2
import imbrie.QPMRStar
import imbrie.QPMR
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef

/-! # QFGeoMeas · `measRow` of `QRGF.TopInputsGPFg`: Borel rows of `semF zeroClsF`

Task `geo-r1-meas`. New file; no existing file edited. Log: `QF_GEO_MEAS_log.md`.

Route (the port of `QPMR2.measurable_rowVal` to the filtered run): the row value of `semF zeroClsF` is
`readG (rowII ..) (frunF .. zeroClsF x h.t)` (definitionally), `frunF` at the local input is the box-coordinate
filtered run `QPS8.runHF` at `extB e x` (`QPS8.frunF_eq_runHF`), which is piecewise presented
(`QPS8.runHF_wpm`); `measurable_eref` then gives the Borel property of each of the two energies.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPMR QPT2Cat QPMR2

namespace QFGeoMeas

/-- **Generic**: the rows of `semF zeroClsF` are Borel, at any `T F γ` with Borel `F.D L` and Borel `T.fp`. -/
theorem measurable_row_semF_zero (T : T2Par) (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (c : T2Class) (h : KRow) (hD : DBorel (F.D L)) (hPar : ParBorel T.fp) :
    Measurable ((QPGhE.semF T F γ (QPGhE.zeroClsF T F γ)).row L e c h) := by
  have hw := QPS8.runHF_wpm F T.fp γ L e (QPMRFinal.pieces F T.fp γ) hPar hD (rowOf c) c.hist
    (QPGhE.tstCls c) h.t
  have h1 := measurable_eref hw (lab h.z h.I)
  have h2 := measurable_eref hw (lab h.z' h.I)
  have : (QPGhE.semF T F γ (QPGhE.zeroClsF T F γ)).row L e c h =
      (fun y => Weak.eref (QPS8.runHF F T.fp γ L e (rowOf c) c.hist (QPGhE.tstCls c) y h.t).Y.st
          (lab h.z h.I (QPS8.runHF F T.fp γ L e (rowOf c) c.hist (QPGhE.tstCls c) y h.t).Y.st.plus) -
        Weak.eref (QPS8.runHF F T.fp γ L e (rowOf c) c.hist (QPGhE.tstCls c) y h.t).Y.st
          (lab h.z' h.I (QPS8.runHF F T.fp γ L e (rowOf c) c.hist (QPGhE.tstCls c) y h.t).Y.st.plus)) ∘
        extB e := by
    funext x
    show QPFRow.readG (QPFRow.rowII T F γ L e c h) (QPGhE.frunF T F γ L e c (QPGhE.zeroClsF T F γ) x h.t) = _
    rw [QPS8.frunF_eq_runHF]
    rfl
  rw [this]
  exact (h1.sub h2).comp (measurable_extB e)

/-- **The F3g instance** (the field `measRow` of `QRGF.TopInputsGPFg`). -/
theorem measRow_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) :
    ∀ γ, (QXFinal3.F3g Crec P QUConst.qStar).InRange γ → ∀ L e c h,
    Measurable ((QPGhE.semF (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ
      (QPGhE.zeroClsF (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ)).row L e c h) :=
  fun γ _ L e c h => measurable_row_semF_zero _ _ γ L e c h
    (QPMR.dBorel_F3g (Crec := Crec) P QUConst.qStar L) QPMRStar.parBorel_qStar

end QFGeoMeas
