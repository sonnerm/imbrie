import imbrie.QPCodexWrittenBits
import imbrie.QPCodexEarlyOverlap
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXRec
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsC
import imbrie.QXFinal3
import imbrie.QPGateCAsm
import imbrie.QPGateCTop
import imbrie.QPT2CatCode
import imbrie.QPBXTCLinkF3
import imbrie.QPMergeTop
import imbrie.QPSpineSel
import imbrie.QPBXTCCertPL

/-! # The Imbrie reduction with the numeric bits actually written

At each surviving physical labelling use the canonical guide on the reference
cut. Keep every row when measuring the cost. The selected encoder can omit
rows, so this one measurement bounds its numeric cost. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPT2Cover QPT2Code QPBXT QPBXTC QPBXTC.CLEx
open QPCodex.CellRule
open QXFinal3 QPGateC QPT2Cat QPBXTCLink QPMerge QPSpine QPBXTCCertP

namespace QPCodex.CellAsm

section Term
variable {F : RuleFam} {γ : ℝ} (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L)
local notation "cells" => physicalCells F γ L ω j i t (Y.cut L ω j i t)
local notation "cursor" => (CD.lo (key F γ ω L j i) + 1)

/-- The compiled two-pass numeric cost with every row of the term retained. -/
def allRowBits : ℕ :=
  ((compile (toTermF3 cells (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    cursor (fun _ => false) (toL τ)).flow).map fbits).sum

/-- Any selection at the reference cut fits the all-rows bit count. -/
theorem term_writtenBits_le (Y' : YRuleC F γ) (he : Y'.cut = Y.cut) :
    ((compile ((toLExpF3 Y').code L ω j i t τ).flow).map fbits).sum ≤ allRowBits Y L ω j i t τ := by
  unfold allRowBits
  rw [← he]
  exact writtenBits_le_allRows _ _ _ _ _ _ _ _

end Term

section Star
variable (P : DisorderLaw)
local notation "F" => F3 P QUConst.qStar
local notation "Yref" γ => YRuleF3CO (P := P) (q := QUConst.qStar) γ
local notation "Ysel" γ => YRuleF3COG (P := P) (q := QUConst.qStar) γ

/-- One all-rows numeric measurement on each surviving reference labelling. -/
def AllRowsBitsBound (γ : ℝ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpF3 (Yref γ)) L ω j i t,
      allRowBits (Yref γ) L ω j i t τ ≤ 50000 * grade F γ ω L j i

theorem selectedBits_of_allRows {γ : ℝ} (hb : AllRowsBitsBound P γ) : SelectedBitsBound P γ := by
  intro L ω j i t hf τ hτ
  have he := yRuleF3COG_cut (P := P) (q := QUConst.qStar) γ
  have href := (survivors_of_cut (Yref γ) L ω j i t (Ysel γ) he) ▸ hτ
  exact (term_writtenBits_le (Yref γ) L ω j i t τ (Ysel γ) he).trans (hb L ω j i t hf τ href)

/-- The bounded-disorder QA statement from early mask overlap, all-rows numeric
bits, first-pass labels and the original selection, geometry and Type I hypotheses. -/
theorem qaStatement_spineI_of_writtenBits (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (he : ∀ γ, (F).InRange γ → EarlyOverlapBound P QUConst.qStar γ)
    (hb : ∀ γ, (F).InRange γ → AllRowsBitsBound P γ)
    (hw : ∀ γ, (F).InRange γ → LabelBound P QUConst.qStar γ 35000)
    (hCls : ∀ γ, (F).InRange γ → ClsInputsW P γ (geoI F γ (ι γ)))
    (hI : ∀ γ, (F).InRange γ → YInertR F γ (cutYO F γ (2 / 3)) (geoI F γ (ι γ)))
    (hGeo : ∀ γ (hγ : (F).InRange γ), GeoOpenR P (geoI F γ (ι γ)) hγ (ledSp P γ))
    (hD : DanFieldsQ P) : ImbrieModel.QAStatement P := by
  apply qaStatement_of_remaining3CertG P (remaining3CertG_at (QUConst.condQ_qStar P).S_pos
    QPMRStar.parBorel_qStar (danFieldsAt_qStar hD) _)
  intro γ hγ
  apply bx_of_flow P hγ _ (selCertG_spineI P hγ (ι γ) (QPCodex.ledgOK_sp P hγ)
    (hCls γ hγ) (hI γ hγ) (hGeo γ hγ))
  exact flow_of_selected_costs (selectedOps_of_earlyOverlap P hγ (he γ hγ))
    (selectedBits_of_allRows P (hb γ hγ)) (hw γ hγ)

end Star
end QPCodex.CellAsm
