import imbrie.QPCodexGuideRows
import imbrie.QPCodexCellRuleBits
import imbrie.QPCodexRotationMaskF3
import imbrie.QPGateCAsm
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsC
import imbrie.QPBXEncF
import imbrie.QXFinal3

/-! # The three encoder estimates at the route-(C) selection

All estimates concern surviving labellings of capped physical shells. The
rotation masks depend on the cut. Equality of the minimizing guides transfers
the remaining two estimates to the selected rows at this cut. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPT2Cover QPT2Code QPBXT QPBXTC CLEx QPBXEncF
open QXFinal3 QPGateC QPCodex.CellRule QPCodex.RotationMask

namespace QPCodex.CellAsm

section Term
variable {F : RuleFam} {γ : ℝ} (Y : YRuleC F γ)
variable (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
  (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L)
local notation "cells" => physicalCells F γ L ω j i t (Y.cut L ω j i t)
local notation "rowKeep" => (fun (σ : SInfo L) (_ : QPT2Cat.KRow) => Y.keep L ω j i t τ σ)
local notation "cursor" => (CD.lo (key F γ ω L j i) + 1)

/-- Bit cost at the guide chosen by the third encoder. -/
def termBits : ℕ :=
  bits3 cells (usubF (toL τ))
    (gOpt3 cells (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) rowKeep cursor (toL τ))
    (toL τ) [] cursor

/-- Minimum first-pass label length for the same term and cut. -/
def termLabels : ℕ :=
  labF3 cells (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) rowKeep cursor (toL τ)

/-- At a fixed cut, changing the kept rows preserves the chosen guide and its bit cost. -/
theorem termBits_of_cut (Y' : YRuleC F γ) (he : Y'.cut = Y.cut) :
    termBits Y' L ω j i t τ = termBits Y L ω j i t τ := by
  unfold termBits
  rw [he]
  exact congrArg (fun g => bits3 cells (usubF (toL τ)) g (toL τ) [] cursor)
    (gOpt3_rows_eq cells _ _ _ _ _ _ _)

/-- The minimum label cost is independent of the row selection at a fixed cut. -/
theorem termLabels_of_cut (Y' : YRuleC F γ) (he : Y'.cut = Y.cut) :
    termLabels Y' L ω j i t τ = termLabels Y L ω j i t τ := by
  unfold termLabels
  rw [he]
  exact labF3_rows_eq cells _ _ _ _ _ _ _

/-- The length estimate applied to the code that uses this rule's actual keep and pivot. -/
theorem term_ops :
    (QPT2Code.compile ((toLExpF3 Y).code L ω j i t τ).flow).length ≤
      4 + 3 * QPBXFlow.opsB (toL τ) + 8 * portF3 cells (usubF (toL τ)) (toL τ) [] :=
  opsCF3 cells (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) rowKeep cursor (pivRC Y L ω j i t) (toL τ)

/-- The survivor list depends only on the cut. -/
theorem survivors_of_cut (Y' : YRuleC F γ) (he : Y'.cut = Y.cut) :
    ltsC (toLExpF3 Y') L ω j i t = ltsC (toLExpF3 Y) L ω j i t := by
  rw [ltsC_F3, ltsC_F3, QPBXF.ltsC_ofCut he]

end Term

section Run
variable (P : DisorderLaw) (q : Par) (γ : ℝ)
local notation "F" => F3 P q
local notation "Yref" => QPBXTCLink.YRuleF3CO (P := P) (q := q) γ
local notation "Ysel" => YRuleF3COG (P := P) (q := q) γ

/-- Maximum number of rotation masks charging one site at one clock. -/
def MultiplicityBound (d : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpF3 Yref) L ω j i t,
      physicalMultiplicity F γ L ω j i t (YRuleC.cut Yref L ω j i t) τ ≤ d

/-- Twice the single-pass bit cost per grade. This form uses integer coefficients. -/
def TwiceBitsBound (b : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpF3 Yref) L ω j i t,
      2 * termBits Yref L ω j i t τ ≤ b * grade F γ ω L j i

/-- First-pass label length per grade. -/
def LabelBound (w : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpF3 Yref) L ω j i t,
      termLabels Yref L ω j i t τ ≤ w * grade F γ ω L j i

end Run

section Operations
variable {P : DisorderLaw} {q : Par} {γ : ℝ} (hγ : (F3 P q).InRange γ)
local notation "F" => F3 P q
local notation "Yref" => QPBXTCLink.YRuleF3CO (P := P) (q := q) γ
local notation "Ysel" => YRuleF3COG (P := P) (q := q) γ
variable {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (F3 P q) γ ω L j).ord.idx}
  {t : ShellIx (St (F3 P q) γ ω L j).aIdx} (hf : CapFail (F3 P q) γ L ω j i t)
  {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpF3 (YRuleF3COG (P := P) (q := q) γ)) L ω j i t)

include hγ hf hτ in
theorem treeOps_le :
    4 + QPBXFlow.opsB (toL τ) ≤ 151 * grade F γ ω L j i := by
  have href : τ ∈ ltsC (toLExpC Yref) L ω j i t :=
    (ltsC_F3 Yref L ω j i t) ▸ ((survivors_of_cut Yref L ω j i t Ysel (yRuleF3COG_cut γ)) ▸ hτ)
  have h := QPBXRun.opsRun_F3O_K (P := P) (q := q) γ hγ (QPBXTCCresFin.spine_F3 hγ)
    (QPBXTCCresFin.coinc_F3 hγ _) (Ko := 151) le_rfl L ω j i t hf τ href
  exact_mod_cast h

private theorem combine_ops {len tree ports n : ℕ} (ht : 4 + tree ≤ 151 * n)
    (hp : 4 * ports ≤ 7567 * n) (hl : len ≤ 4 + 3 * tree + 8 * ports) : len ≤ 15587 * n := by
  omega

include hγ hf hτ in
/-- Transfer the port bound at the common cut. Apply the operation estimate
to the third code with the route-(C) keep and pivot. -/
theorem selected_ops_of_three
    (hd : physicalMultiplicity F γ L ω j i t (YRuleC.cut Ysel L ω j i t) τ ≤ 3) :
    (QPT2Code.compile ((toLExpF3 Ysel).code L ω j i t τ).flow).length ≤ 15587 * grade F γ ω L j i := by
  have href : τ ∈ ltsC (toLExpF3 Yref) L ω j i t :=
    (survivors_of_cut Yref L ω j i t Ysel (yRuleF3COG_cut γ)) ▸ hτ
  have he := yRuleF3COG_cut (P := P) (q := q) γ
  rw [he] at hd
  have hp := (portF3_and_ops_of_three (P := P) (q := q) hγ i t hf href hd).2.1
  rw [← he] at hp
  exact combine_ops (treeOps_le (P := P) (q := q) hγ hf hτ) hp (term_ops Ysel L ω j i t τ)

end Operations

section Star
variable {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
local notation "F" => F3 P QUConst.qStar
local notation "Yref" => QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ
local notation "Ysel" => YRuleF3COG (P := P) (q := QUConst.qStar) γ
variable (P γ) in
/-- The operation budget of the selected physical encoder at the frozen constants. -/
def SelectedOpsBound : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpF3 Ysel) L ω j i t,
      (QPT2Code.compile ((toLExpF3 Ysel).code L ω j i t τ).flow).length ≤ 20000 * grade F γ ω L j i

variable (P γ) in
/-- Numeric bits in the actual selected code, counting both passes. -/
def SelectedBitsBound : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpF3 Ysel) L ω j i t,
      ((QPT2Code.compile ((toLExpF3 Ysel).code L ω j i t τ).flow).map fbits).sum ≤
        50000 * grade F γ ω L j i

/-- Combine the two code counts with the first-pass label budget. -/
theorem flow_of_selected_costs (hop : SelectedOpsBound P γ) (hb : SelectedBitsBound P γ)
    (hw : LabelBound P QUConst.qStar γ 35000) : FlowBC (toLExpF3 Ysel) (cBX QUConst.qStar) := by
  intro L ω j i t hf τ hτ
  let n := grade F γ ω L j i
  let T := (toLExpF3 Ysel).code L ω j i t τ
  have href : τ ∈ ltsC (toLExpF3 Yref) L ω j i t :=
    (survivors_of_cut Yref L ω j i t Ysel (yRuleF3COG_cut γ)) ▸ hτ
  have hwin : ((QPT2Code.compile T.flow).map wlen).sum = 2 * termLabels Ysel L ω j i t τ :=
    win_toTermF3 _ _ _ _ _ _ (toL τ)
  have hlab := hw L ω j i t hf τ href
  rw [termLabels_of_cut Yref L ω j i t τ Ysel (yRuleF3COG_cut γ)] at hwin
  obtain ⟨hcO, hcB, hcW⟩ := (QUConst.condQ_qStar P).flow_eq
  change ((QPT2Code.compile T.flow).length : ℝ) ≤ QUConst.qStar.cO * n ∧
    (((QPT2Code.compile T.flow).map fbits).sum : ℝ) ≤ QUConst.qStar.cB * n ∧
    (((QPT2Code.compile T.flow).map wlen).sum : ℝ) ≤ QUConst.qStar.cW * n
  rw [hcO, hcB, hcW]
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast hop L ω j i t hf τ hτ
  · exact_mod_cast hb L ω j i t hf τ hτ
  · have h : ((QPT2Code.compile T.flow).map wlen).sum ≤ 70000 * n := by
      change _ ≤ _ * grade F γ ω L j i
      omega
    exact_mod_cast h

include hγ in
/-- Combine an operation estimate at the selected rows with the two guide costs. -/
theorem flow_of_selected_ops (hop : SelectedOpsBound P γ) (hb : TwiceBitsBound P QUConst.qStar γ 49849)
    (hw : LabelBound P QUConst.qStar γ 35000) : FlowBC (toLExpF3 Ysel) (cBX QUConst.qStar) := by
  apply flow_of_selected_costs hop _ hw
  intro L ω j i t hf τ hτ
  have href := (survivors_of_cut Yref L ω j i t Ysel (yRuleF3COG_cut γ)) ▸ hτ
  have hbit := hb L ω j i t hf τ href
  have ho := treeOps_le hγ hf hτ
  have hbits : ((QPT2Code.compile ((toLExpF3 Ysel).code L ω j i t τ).flow).map fbits).sum ≤
      2 * termBits Ysel L ω j i t τ + QPBXFlow.opsB (toL τ) :=
    bitsCF3 _ _ _ _ _ _ _
  rw [termBits_of_cut Yref L ω j i t τ Ysel (yRuleF3COG_cut γ)] at hbits
  omega

include hγ in
/-- The selected code fits the three count constants of `qStar`. -/
theorem flow_of_run (hd : MultiplicityBound P QUConst.qStar γ 3) (hb : TwiceBitsBound P QUConst.qStar γ 49849)
    (hw : LabelBound P QUConst.qStar γ 35000) : FlowBC (toLExpF3 Ysel) (cBX QUConst.qStar) := by
  apply flow_of_selected_ops hγ _ hb hw
  intro L ω j i t hf τ hτ
  have href : τ ∈ ltsC (toLExpF3 Yref) L ω j i t :=
    (survivors_of_cut Yref L ω j i t Ysel (yRuleF3COG_cut γ)) ▸ hτ
  have hmult := hd L ω j i t hf τ href
  rw [← yRuleF3COG_cut (P := P) (q := QUConst.qStar) γ] at hmult
  exact (selected_ops_of_three hγ hf hτ hmult).trans (Nat.mul_le_mul_right _ (by decide))

end Star
end QPCodex.CellAsm
