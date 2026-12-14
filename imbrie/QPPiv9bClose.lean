import imbrie.QPPiv9bSpine
import imbrie.QPPiv9bRun
import imbrie.QPRun
import imbrie.QXFinal3
import imbrie.QPSpineSel
import imbrie.QPBXTCLinkF3
import imbrie.QPBXEncGRun
import imbrie.QPBXEncGNowB
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPMergeTop
import imbrie.QPMergeBX
import imbrie.QPGeoFzNum
import imbrie.QPT2CatCode
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPClsWinAsm
import imbrie.QPPiv9aRep

/-! # QPPiv9bClose · the spine with the pivot items of M8 discharged on F3

Round-2 follow-up of M8a (2026-12-08). Log: `QP_PIV9B_log.md`. New file; no existing file edited.

With `QPPiv9b.pivSafeE_F3` (every oracle pair, every `K_A ≥ cQneed`) and `QPPiv9a.boxGdRU_F3` (every
`K_A ≥ cQneed`), the class package `ClsInputsE` reduces to `ClsInputsR`: a radius `K_A ≥ cQneed = 1784109/7`,
an exponent `p'`, the side statements `ActWinR`, `TagNodupR`, and one pair of oracles at which `ClsBudgetsW`
and `HallSlotsW` hold. `qaStatement_spineIR`, `_spineR`, `_spineQCR`: the three spines from `ClsInputsR`.

Note on the cheap oracle: `PivSafeE` now holds at EVERY pair `zs, ps`, so the pivot field carries no
coupling to the oracles at all; whatever content the oracle pair has sits in `ClsBudgetsW` and `HallSlotsW`
(unchanged from `QPCodex.clsInputsW_iff_remaining`). Whether `ps := True` meets those is not checked here.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QXFinal3 QPSpine
open QPBXTCLink QPBXEncGRun QPBXEncGNowB QPBXTCCertP QPMerge QPGeoFz QPT2Cat QPBXTCCls QPClsWin QPPiv9a

namespace QPPiv9b

/-- **The class inputs left after M8** (pivot safety and box-in-guard discharged). -/
def ClsInputsR (P : DisorderLaw) (γ : ℝ) (G : DRGeoP) : Prop :=
  ∃ KA p' : ℝ, QPDRP9.cQneed (F3 P QUConst.qStar) ≤ KA ∧
    ActWinR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) ∧
    TagNodupR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) ∧
    ∃ zs ps : ZsO (F3 P QUConst.qStar) γ,
      ClsBudgetsW (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) QPBXY.kT
        (prPaper KA p') zs ps ∧
      HallSlotsW (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) (T3 P QUConst.qStar) G
        QPBXY.kT (prPaper KA p') zs ps (uFz P γ) (vFz P γ) (KFz P γ) (δFz P γ)

/-- **`ClsInputsR` gives `ClsInputsE`** at every geometry of the spine family `geoI ι`. -/
theorem clsInputsE_of_R {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
    (ι : T2Class → KRow → PX.FH.BirthRec → Prop) (h : ClsInputsR P γ (geoI (F3 P QUConst.qStar) γ ι)) :
    ClsInputsE P γ (geoI (F3 P QUConst.qStar) γ ι) := by
  obtain ⟨KA, p', hK, ha, ht, zs, ps, hc, hh⟩ := h
  have hK0 : 0 ≤ KA := le_trans (by rw [QUConst.cQneed_F3]; norm_num) hK
  exact ⟨KA, p', hK0, boxGdRU_F3 hγ hK p', ha, ht, zs, ps, hc,
    pivSafeE_F3 hγ _ _ (prPaper KA p') hK zs ps, hh⟩

/-- `QPCodex.qaStatement_spineI` with the class package `ClsInputsR`. -/
theorem qaStatement_spineIR (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    {Kc Kf Kw : ℝ} (hKc : Kc ≤ 19245 / 8) (hKf : Kf ≤ 49849 / 2) (hKw : Kw ≤ 35000)
    (hCS : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ConjSum2Stmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kc)
    (hBR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      BitsRunGStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      LabRunAllF2 (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) Kw)
    (hCls : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ClsInputsR P γ (geoI (F3 P QUConst.qStar) γ (ι γ)))
    (hI : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
        (geoI (F3 P QUConst.qStar) γ (ι γ)))
    (hGeo : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ),
      GeoOpenR P (geoI (F3 P QUConst.qStar) γ (ι γ)) hγ (ledSp P γ))
    (hD : QPGateC.DanFieldsQ P) : QAStatement P :=
  qaStatement_spineIE P ι hKc hKf hKw hCS hBR hLR (fun γ hγ => clsInputsE_of_R hγ (ι γ) (hCls γ hγ))
    hI hGeo hD

/-- `QPCodex.qaStatement_spine` with the class package `ClsInputsR`. -/
theorem qaStatement_spineR (P : DisorderLaw) {Kc Kf Kw : ℝ}
    (hKc : Kc ≤ 19245 / 8) (hKf : Kf ≤ 49849 / 2) (hKw : Kw ≤ 35000)
    (hCS : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ConjSum2Stmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kc)
    (hBR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      BitsRunGStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      LabRunAllF2 (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) Kw)
    (hCls : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ClsInputsR P γ (geoSp (F3 P QUConst.qStar) γ))
    (hI : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
        (geoSp (F3 P QUConst.qStar) γ))
    (hGeo : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ),
      GeoOpenR P (geoSp (F3 P QUConst.qStar) γ) hγ (ledSp P γ))
    (hD : QPGateC.DanFieldsQ P) : ImbrieModel.QAStatement P :=
  qaStatement_spineIR P (fun γ => inertSp (F3 P QUConst.qStar) γ) hKc hKf hKw hCS hBR hLR hCls hI hGeo hD

/-- `QPCodex.qaStatement_spineQC` with the class package `ClsInputsR`. -/
theorem qaStatement_spineQCR (P : DisorderLaw) {Kc Kf Kw : ℝ}
    (hKc : Kc ≤ 19245 / 8) (hKf : Kf ≤ 49849 / 2) (hKw : Kw ≤ 35000)
    (hCS : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ConjSum2Stmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kc)
    (hBR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      BitsRunGStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      LabRunAllF2 (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) Kw)
    (hCls : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ClsInputsR P γ (geoSp (F3 P QUConst.qStar) γ))
    (hI : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
        (geoSp (F3 P QUConst.qStar) γ))
    (hGeo : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ),
      GeoOpenR P (geoSp (F3 P QUConst.qStar) γ) hγ (ledSp P γ))
    (hD : DanFieldsQC P) : ImbrieModel.QAStatement P :=
  qaStatement_spineR P hKc hKf hKw hCS hBR hLR hCls hI hGeo (danFieldsQ_of_QC hD)

/-- **Type check**: `qaStatement_spineR` has the type of `QPCodex.qaStatement_spine` with `ClsInputsW`
replaced by `ClsInputsR` (`SpineT` of `QPPiv9bSpine`). -/
theorem spineR_type : type_of% @qaStatement_spineR = SpineT ClsInputsR := rfl

/-- The radius condition of `ClsInputsR` is satisfiable (`K_A = cQneed`). -/
theorem cQneed_le_self (P : DisorderLaw) :
    ∃ KA : ℝ, QPDRP9.cQneed (F3 P QUConst.qStar) ≤ KA := ⟨_, le_rfl⟩

end QPPiv9b
