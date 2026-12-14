import imbrie.QPCodexShellAddressBudget
import imbrie.QPCodexPhysicalRowBitsF3
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsC
import imbrie.QPBXEncF
import imbrie.QPCodexCellRule
import imbrie.QPCodexCellRuleRun
import imbrie.QXFinal3
import imbrie.QPGateCTop
import imbrie.QPT2CatCode
import imbrie.QPBXTCLinkF3
import imbrie.QPSpineSel
import imbrie.QPBXTCCertPL

/-! # Principal shell fields in the physical F3 encoder

The numeric cost of the compiled all-rows code splits into the actual
principal slot fields and all remaining operations. The existing bit and
operation estimates pay the former on every surviving reference labelling.
The remaining estimate is an explicit hypothesis of the QA reduction. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPT2Cover QPT2Code QPBXT QPBXTC QPBXTC.CLEx QPBXEncF
open QPCodex.CellRule QPCodex.PhysicalRowBits QPCodex.ShellAddress
open QXFinal3 QPGateC QPT2Cat QPBXTCLink QPSpine QPBXTCCertP

namespace QPCodex.ShellAddress
variable {L : ℕ}

/-- Numeric bits in both residual passes using the same minimizing guide
as the compiled code, restricted to the physical cell masks. -/
def residualBits (cells : Cells L) (plusAt : ℕ → Config L) (v : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (q : ℤ) (τ : LEx L) : ℕ :=
  cost (residualPass plusAt v keep (usubF τ)
    (restrictGuide cells (usubF τ) τ (gOpt3 cells plusAt v keep q τ)) τ [] q (fun _ => false))

/-- The measured marker contribution from the same guide as the residual flows. -/
def markerBits (cells : Cells L) (plusAt : ℕ → Config L) (v : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (q : ℤ) (τ : LEx L) : ℕ :=
  orientationBits (restrictGuide cells (usubF τ) τ (gOpt3 cells plusAt v keep q τ)) τ []

theorem written_split (cells : Cells L) (plusAt : ℕ → Config L) (v : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) (h : Placed τ q) :
    let a := ((compile (toTermF3 cells plusAt v keep q piv τ).flow).map fbits).sum
    let r := residualBits cells plusAt v keep q τ
    let b := markerBits cells plusAt v keep q τ
    a = r + b + (a - (r + b)) ∧ a - (r + b) ≤ addressAllowance τ := by
  dsimp only
  rw [writtenBits_eq_passes, flF3_eq]
  obtain ⟨hl, hu, _⟩ := pass_estimate plusAt v keep (usubF τ)
    (restrictGuide cells (usubF τ) τ (gOpt3 cells plusAt v keep q τ)) τ [] q (fun _ => false) h
  simp only [residualBits, markerBits, cost] at hl hu ⊢
  omega

end QPCodex.ShellAddress

namespace QPCodex.CellAsm

/-- All remaining numeric fields. This includes word anchors, connector jumps,
word and colleague slots, opaque leaves, rotation ports, and word headers. -/
def shellResidualBits {F : RuleFam} {γ : ℝ} (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) : ℕ :=
  residualBits (physicalCells F γ L ω j i t (Y.cut L ω j i t)) (plusRun F γ ω L)
    (QPT2RL.actRow F γ L ω) (fun _ _ => true) (CD.lo (key F γ ω L j i) + 1) (toL τ)

/-- The measured orientation bits in both passes at the principal slots. -/
def shellMarkerBits {F : RuleFam} {γ : ℝ} (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) : ℕ :=
  markerBits (physicalCells F γ L ω j i t (Y.cut L ω j i t)) (plusRun F γ ω L)
    (QPT2RL.actRow F γ L ω) (fun _ _ => true) (CD.lo (key F γ ω L j i) + 1) (toL τ)

/-- Numeric bits in the actual principal entry and exit offsets and row payloads.
The exact split below verifies that the subtraction does not truncate. -/
def shellAddressRowBits {F : RuleFam} {γ : ℝ} (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) : ℕ :=
  allRowBits Y L ω j i t τ - (shellResidualBits Y L ω j i t τ + shellMarkerBits Y L ω j i t τ)

/-- All numeric bits removed by suppressing the actual principal slot wrappers. -/
def shellFieldBits {F : RuleFam} {γ : ℝ} (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) : ℕ :=
  shellMarkerBits Y L ω j i t τ + shellAddressRowBits Y L ω j i t τ

section Run
variable {P : DisorderLaw} {q : Par} {γ : ℝ} (hγ : (F3 P q).InRange γ)
local notation "F" => F3 P q
local notation "Yref" => YRuleF3CO (P := P) (q := q) γ
variable {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (F3 P q) γ ω L j).ord.idx}
    {t : ShellIx (St (F3 P q) γ ω L j).aIdx} (hf : CapFail (F3 P q) γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ ltsC (toLExpF3 (YRuleF3CO (P := P) (q := q) γ)) L ω j i t)

include hγ hf hτ in
/-- Each physical principal window is nonempty and the seed factor calls
its shell at the window minimum, for any incoming root cursor. -/
theorem principalSlots_placed (c : ℤ) : Placed (toL τ) c := by
  let cut := YRuleC.cut Yref L ω j i t
  have ha : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t) := (List.mem_filter.mp hτ).1
  exact placed_toL τ (QPBXTCStruct.clt_root F γ ω L cut j i t τ ha)
    (shellSlots_at_cap (P := P) (q := q) (i := i) (t := t) (τ := τ) hγ hf cut ha) c

include hγ hf hτ in
/-- The measured ports and the retained rows, for any row selection and pivot
flags at the reference cut. The minimizing guide belongs to that selection. -/
theorem writtenBits_shellAddresses (keep : SInfo L → KRow → Bool) (piv : PX.FH.BirthRec → Bool) :
    let cells := physicalCells F γ L ω j i t (YRuleC.cut Yref L ω j i t)
    let plusAt := plusRun F γ ω L
    let v := QPT2RL.actRow F γ L ω
    let c := CD.lo (key F γ ω L j i) + 1
    let a := ((compile (toTermF3 cells plusAt v keep c piv (toL τ)).flow).map fbits).sum
    let r := residualBits cells plusAt v keep c (toL τ)
    let b := markerBits cells plusAt v keep c (toL τ)
    a = r + b + (a - (r + b)) ∧ 3 * (a - (r + b)) ≤ 4 * (7217 * grade F γ ω L j i) := by
  let cut := YRuleC.cut Yref L ω j i t
  have ha : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t) := (List.mem_filter.mp hτ).1
  let c := CD.lo (key F γ ω L j i) + 1
  have hp := principalSlots_placed (P := P) (q := q) (i := i) (t := t) hγ hf hτ c
  obtain ⟨he, hu⟩ := written_split (physicalCells F γ L ω j i t cut) (plusRun F γ ω L)
    (QPT2RL.actRow F γ L ω) keep c piv (toL τ) hp
  have hs := shellSlots_at_cap (P := P) (q := q) (i := i) (t := t) (τ := τ) hγ hf cut ha
  have hb := addresses_rows_le_bitsB (toL τ) hs c
  have hB := QPBXBitsInv.bitsRun_F3O (P := P) (q := q) γ hγ (Kb := 7217) le_rfl L ω j i t hf τ
    (show τ ∈ ltsC (toLExpC Yref) L ω j i t from hτ)
  have hN : QPBXFlow.bitsB (toL τ) c ≤ 7217 * grade F γ ω L j i := by exact_mod_cast hB
  exact ⟨he, (Nat.mul_le_mul_left 3 hu).trans (hb.trans (Nat.mul_le_mul_left 4 hN))⟩

include hγ hf hτ in
/-- Exact split of the compiled all-rows cost and the joint bound before markers. -/
theorem allRowBits_shellAddresses :
    allRowBits Yref L ω j i t τ = shellResidualBits Yref L ω j i t τ + shellFieldBits Yref L ω j i t τ ∧
    3 * shellAddressRowBits Yref L ω j i t τ ≤ 4 * (7217 * grade F γ ω L j i) := by
  obtain ⟨he, hu⟩ := writtenBits_shellAddresses (P := P) (q := q) (i := i) (t := t)
    hγ hf hτ (fun _ _ => true) (fun _ => false)
  refine ⟨?_, hu⟩
  rw [shellFieldBits, ← Nat.add_assoc]
  exact he

include hγ hf hτ in
/-- Bound on the complete principal fields, including at most two marker bits per shell. -/
theorem allRowBits_split_shellFields :
    allRowBits Yref L ω j i t τ = shellResidualBits Yref L ω j i t τ + shellFieldBits Yref L ω j i t τ ∧
    3 * shellFieldBits Yref L ω j i t τ ≤ 4 * (7217 * grade F γ ω L j i) + 6 * shellCount (toL τ) := by
  obtain ⟨he, hu⟩ := allRowBits_shellAddresses (P := P) (q := q) (i := i) (t := t) hγ hf hτ
  have hm : shellMarkerBits Yref L ω j i t τ ≤ 2 * shellCount (toL τ) := orientationBits_le _ _ _
  exact ⟨he, by unfold shellFieldBits; omega⟩

include hγ hf hτ in
/-- A grade-only estimate including both orientation markers. -/
theorem shellFieldBits_le_grade :
    4 * shellFieldBits Yref L ω j i t τ ≤ 38541 * grade F γ ω L j i := by
  have ha := (allRowBits_split_shellFields (P := P) (q := q) (i := i) (t := t) hγ hf hτ).2
  have ht := QPBXTCStruct.clt_root F γ ω L (YRuleC.cut Yref L ω j i t) j i t τ (List.mem_filter.mp hτ).1
  have hm := shellCount_le_opsB τ ht
  have hb := QPBXRun.opsRun_F3O_K (P := P) (q := q) γ hγ (QPBXTCCresFin.spine_F3 hγ)
    (QPBXTCCresFin.coinc_F3 hγ _) (Ko := 151) le_rfl L ω j i t hf τ
    (show τ ∈ ltsC (toLExpC Yref) L ω j i t from hτ)
  have hn : 4 + QPBXFlow.opsB (toL τ) ≤ 151 * grade F γ ω L j i := by exact_mod_cast hb
  omega

end Run

section Star
variable (P : DisorderLaw)
local notation "F" => F3 P QUConst.qStar
local notation "Yref" γ => YRuleF3CO (P := P) (q := QUConst.qStar) γ

/-- Residual numeric cost per grade, in quarters of a bit to avoid rounding. -/
def ShellResidualBitsBound (γ : ℝ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpF3 (Yref γ)) L ω j i t,
      4 * shellResidualBits (Yref γ) L ω j i t τ ≤ 161459 * grade F γ ω L j i

theorem allRowsBitsBound_of_shellResidual {γ : ℝ} (hγ : (F).InRange γ)
    (hr : ShellResidualBitsBound P γ) : AllRowsBitsBound P γ := by
  intro L ω j i t hf τ hτ
  obtain ⟨he, _⟩ := allRowBits_split_shellFields (P := P) (q := QUConst.qStar) (i := i) (t := t) hγ hf hτ
  have hs := shellFieldBits_le_grade (P := P) (q := QUConst.qStar) (i := i) (t := t) hγ hf hτ
  have h := hr L ω j i t hf τ hτ
  omega

/-- The QA reduction with only the residual numeric operations in its bit hypothesis. -/
theorem qaStatement_spineI_of_shellResidual (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (he : ∀ γ, (F).InRange γ → EarlyOverlapBound P QUConst.qStar γ)
    (hb : ∀ γ, (F).InRange γ → ShellResidualBitsBound P γ)
    (hw : ∀ γ, (F).InRange γ → LabelBound P QUConst.qStar γ 35000)
    (hCls : ∀ γ, (F).InRange γ → ClsInputsW P γ (geoI F γ (ι γ)))
    (hI : ∀ γ, (F).InRange γ → YInertR F γ (cutYO F γ (2 / 3)) (geoI F γ (ι γ)))
    (hGeo : ∀ γ (hγ : (F).InRange γ), GeoOpenR P (geoI F γ (ι γ)) hγ (ledSp P γ))
    (hD : DanFieldsQ P) : ImbrieModel.QAStatement P :=
  qaStatement_spineI_of_writtenBits P ι he (fun γ hγ => allRowsBitsBound_of_shellResidual P hγ (hb γ hγ))
    hw hCls hI hGeo hD

end Star
end QPCodex.CellAsm

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPCodex.CellAsm
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : Par} {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
variable {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (F3g Crec P q) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx} (hf : CapFail (F3g Crec P q) γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ ltsC (toLExpF3 (YRuleF3COg Crec (P := P) (q := q) γ)) L ω j i t)
local notation "F" => (F3g Crec) P q
local notation "Yref" => YRuleF3COg Crec (P := P) (q := q) γ
include hγ hf hτ in
theorem principalSlots_placedg (c : ℤ) : Placed (toL τ) c := by
  let cut := YRuleC.cut Yref L ω j i t
  have ha : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t) := (List.mem_filter.mp hτ).1
  exact placed_toL τ (QPBXTCStruct.clt_root F γ ω L cut j i t τ ha)
    (shellSlots_at_capg (P := P) (q := q) (i := i) (t := t) (τ := τ) hγ hf cut ha) c

end QPCodex.CellAsm
