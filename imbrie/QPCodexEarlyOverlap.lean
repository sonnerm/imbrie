import imbrie.QPCodexRotationSpineF3
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2Cover
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXEncF
import imbrie.QPBXEncFRun
import imbrie.QPBXEncFChkFix
import imbrie.QPLiveMRed
import imbrie.QPCodexCellRuleRun
import imbrie.QPCodexCellRuleOps
import imbrie.QPCodexRotationMask
import imbrie.QXFinal3
import imbrie.QPGateCAsm
import imbrie.QPGateCTop
import imbrie.QPT2CatCode
import imbrie.QPBXTCLinkF3
import imbrie.QPMergeTop
import imbrie.QPSpineSel
import imbrie.QPBXTCCertPL
import imbrie.QPCodexCellAsm

/-! # The operation budget from repeated charges before word formation

At each eligible site and clock, the first mask charge is covered by the
physical birth budget. Every further charge is counted with its multiplicity.
All such repeats occur strictly before the root word forms. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX QPRun QPBXM QPT2Cover QPBXTC CLEx QPBXEncF QPBXEncFChk QPLiveM
open QPCodex.CellRule QPCodex.RotationMask QPCodex.RotationSpine
open QXFinal3 QPGateC QPT2Cat QPBXTCLink QPMerge QPSpine QPBXTCCertP

namespace QPCodex.CellAsm

section Physical
variable (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx)
    (cut : Note L → Bool) (τ : CLEx L)
local notation "formation" => RecordClocks.ord (historyClocks F γ ω L j) i
local notation "W" => rootS (texShellAtC F γ ω L j i t)
local notation "N" => newCells F γ ω L
local notation "clk" => physicalClock F γ L ω j i t cut
local notation "cells" => physicalCells F γ L ω j i t cut
local notation "U" => usubF (toL τ)
local notation "hits" => fun s x => maskCount clk cells U s x (toL τ) []

/-- Count each occurrence after the first at each newborn site and early clock. -/
def earlyOverlap : ℕ :=
  ∑ s ∈ range formation, ∑ x ∈ W ∩ N s, (hits s x - 1)

/-- One charge per newborn site over all clocks suffices in addition to the early repeats. -/
theorem maskMass_le_births_add_overlap {C θ β : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ β K) (hω : AJGood.UnitBox ω)
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) :
    maskMass cells U (toL τ) [] ≤ (∑ s ∈ range j, (W ∩ N s).card) +
      earlyOverlap F γ ω L j i t cut τ := by
  have hearly : (∑ s ∈ range formation, massAt F γ ω L j i t cut τ s) ≤
      (∑ s ∈ range formation, (W ∩ N s).card) + earlyOverlap F γ ω L j i t cut τ := by
    rw [earlyOverlap, ← sum_add_distrib]
    apply sum_le_sum
    intro s _
    calc
      _ ≤ ∑ x ∈ W ∩ N s, (1 + (hits s x - 1)) :=
        sum_le_sum fun x _ => by change hits s x ≤ 1 + (hits s x - 1); omega
      _ = _ := by simp [sum_add_distrib]
  have hlate := suffix_mass_le_births F γ ω L j i t cut τ
  have hj := ((historyClocks_le_pred F γ ω L j).1 i).trans (Nat.sub_le j 1)
  have hsum := sum_range_add_sum_Ico (fun s => (W ∩ N s).card) hj
  rw [physical_maskMass_split F γ ω L j i t cut τ h hω hτ]
  omega

end Physical

section Budget
variable {P : DisorderLaw} {q : Par} {γ : ℝ}
local notation "F" => F3 P q
local notation "Yref" => YRuleF3CO (P := P) (q := q) γ
local notation "Ysel" => YRuleF3COG (P := P) (q := q) γ

variable (P q γ) in
/-- Aggregate allowance for repeated charges in surviving terms at the reference cut. -/
def EarlyOverlapBound : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpF3 Yref) L ω j i t,
      16 * earlyOverlap F γ ω L j i t (YRuleC.cut Yref L ω j i t) τ ≤ 14301 * grade F γ ω L j i

variable (hγ : (F3 P q).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    (i : (St (F3 P q) γ ω L j).ord.idx) (t : ShellIx (St (F3 P q) γ ω L j).aIdx)
    (hf : CapFail (F3 P q) γ L ω j i t)
local notation "W" => rootS (texShellAtC F γ ω L j i t)
local notation "N" => newCells F γ ω L
local notation "n" => grade F γ ω L j i

include hγ hf in
private theorem site_clocks_le : (∑ s ∈ range j, (W ∩ N s).card) ≤ 309 * n := by
  have hb : ∑ s ∈ range j, (runsMeet (N s) W).card ≤ 309 * n := by
    exact_mod_cast tracked_birth_mass_F3 hγ j i t hf
  exact (sum_le_sum fun s _ => card_le_card (inter_sub_runsMeet (N s) W)).trans hb

include hγ hf in
/-- Each extra charge can cost at most 16 operations in the selected code.
The first charges and the term structure together cost at most 5699 per grade. -/
theorem selected_ops_le_earlyOverlap {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpF3 Ysel) L ω j i t) :
    (QPT2Code.compile ((toLExpF3 Ysel).code L ω j i t τ).flow).length ≤
      5699 * n + 16 * earlyOverlap F γ ω L j i t (YRuleC.cut Yref L ω j i t) τ := by
  let cut := YRuleC.cut Ysel L ω j i t
  let cells := physicalCells F γ L ω j i t cut
  let U := usubF (toL τ)
  have hlab : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t) := (List.mem_filter.mp hτ).1
  have hm := maskMass_le_births_add_overlap F γ ω L j i t cut τ (QXFinal.legal_X P.densityBound hγ) hf.1 hlab
  have hb := site_clocks_le hγ i t hf
  have hc := cpF3_le_maskMass cells U (toL τ) []
  have hp := portF3_le_cpF3 cells U (toL τ) []
  have ht := treeOps_le hγ hf hτ
  have hl := term_ops Ysel L ω j i t τ
  change maskMass cells U (toL τ) [] ≤ _ at hm
  change _ ≤ 4 + 3 * QPBXFlow.opsB (toL τ) + 8 * portF3 cells U (toL τ) [] at hl
  rw [← yRuleF3COG_cut (P := P) (q := q) γ]
  change _ ≤ 5699 * n + 16 * earlyOverlap F γ ω L j i t cut τ
  omega

end Budget

section Star
variable (P : DisorderLaw)
local notation "F" => F3 P QUConst.qStar
local notation "T2" => T3 P QUConst.qStar

/-- The aggregate repeat allowance pays the selected operation count. -/
theorem selectedOps_of_earlyOverlap {γ : ℝ} (hγ : (F).InRange γ)
    (he : EarlyOverlapBound P QUConst.qStar γ) : SelectedOpsBound P γ := by
  intro L ω j i t hf τ hτ
  have href := (survivors_of_cut (YRuleF3CO (P := P) (q := QUConst.qStar) γ) L ω j i t _
    (yRuleF3COG_cut γ)) ▸ hτ
  have h := he L ω j i t hf τ href
  have hop := selected_ops_le_earlyOverlap hγ i t hf hτ
  omega

/-- Original selection, Type I and geometry assumptions, with aggregate early
overlap in place of a uniform multiplicity limit on rotations. -/
theorem qaStatement_spineI_of_earlyOverlap (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (he : ∀ γ, (F).InRange γ → EarlyOverlapBound P QUConst.qStar γ)
    (hb : ∀ γ, (F).InRange γ → TwiceBitsBound P QUConst.qStar γ 49849)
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
  apply flow_of_selected_ops hγ _ (hb γ hγ) (hw γ hγ)
  exact selectedOps_of_earlyOverlap P hγ (he γ hγ)

end Star
end QPCodex.CellAsm
