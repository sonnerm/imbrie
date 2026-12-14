import imbrie.QRM5Bounds
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXEncF
import imbrie.QPCodexCellRule
import imbrie.QPCodexCellRuleRun
import imbrie.QPCodexShellAddress
import imbrie.QPCodexShellAddressF3
import imbrie.QPCodexCellAsmFlow
import imbrie.QPBXMEx
import imbrie.QXFinal3
import imbrie.QPGateCTop
import imbrie.QPT2CatCode
import imbrie.QPBXTCLinkF3
import imbrie.QPSpineSel
import imbrie.QPBXTCCertPL

/-! # QRM5 · assembly: `ShellResidualBitsBound` from the four log-distance components (M5)

On every surviving capped F3 reference labelling (`qStar`):

* `shellResidualBits = (shellParts …).total` exactly (`shellResidualBits_split`);
* headers, markers and retained slot ports are paid by the proved physical
  estimates `opsB ≤ 151 n - 4` and `bitsB ≤ 7217 n`
  (`easyParts_le_grade`: `3 · 4 · (hdr + mark + slot) ≤ 116227 n`);
* what is left is `hardBits = anc + jmp + leaf + rot`: word-anchor moves,
  connector jumps, opaque leaves and rotation ports. Each is a sum, over items, of
  the binary length of a cursor-relative offset.

`shellResidual_of_hard` turns the residual hypothesis `HardResidualBound`
(`4 · hardBits ≤ 122716 n`) into `ShellResidualBitsBound`, and
`qaStatement_spineI_of_hard` is the QA reduction with that hypothesis in place of
`ShellResidualBitsBound`. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPT2Cover QPBXT QPBXTC CLEx QPBXEncF
open QPCodex.CellRule QPCodex.ShellAddress
open QPCodex.CellAsm QPBXM
open QXFinal3 QPGateC QPT2Cat QPBXTCLink QPSpine QPBXTCCertP

namespace QRM5
variable {L : ℕ}

/-! ## The plan shape -/

theorem npSlots_labelingsC (cut : Note L → Bool) :
    ∀ e : CEx L, ∀ τ ∈ labelingsC (stdPlanC cut) e, NPSlots (toL τ)
  | .tex e, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha
      trivial
  | .leaf k X, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha
      trivial
  | .res lg e n sh D, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha
      trivial
  | .pinch e, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      exact ⟨fun _ => rfl, npSlots_labelingsC cut e b hb⟩
  | .offd e, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      exact ⟨fun _ => rfl, npSlots_labelingsC cut e b hb⟩
  | .conj T e, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      exact ⟨fun _ => rfl, npSlots_labelingsC cut e b hb⟩
  | .note m e, a, ha => by
      by_cases hc : cut m = true
      · simp only [labelingsC, stdPlanC, hc, ite_true, List.mem_singleton] at ha
        subst ha
        trivial
      · simp only [labelingsC, stdPlanC, hc, Bool.false_eq_true, ite_false, List.mem_flatMap,
          List.mem_map] at ha
        obtain ⟨w, -, b, hb, rfl⟩ := ha
        exact ⟨fun _ => rfl, npSlots_labelingsC cut e b hb⟩
  | .word c s m sh, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := ha
      refine ⟨?_, npSlots_labelingsC cut s a0 ha0, fun k => ?_⟩
      · unfold stdPlanC
        dsimp only
        split <;> first | rfl | (exfalso; omega) | (rename_i h _; cases h)
      · have hk := QPBXT.mem_choices_iff hf k
        simp only [List.mem_flatMap, List.mem_map] at hk
        obtain ⟨w, -, b, hb, hfk⟩ := hk
        show NPSlots (toL (f k).2)
        rw [← hfk]
        exact npSlots_labelingsC cut (sh k) b hb
  | .shell σ c κ0 p n nums cs, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := ha
      refine ⟨rfl, ⟨fun h => absurd h (by simp [isShell]), npSlots_labelingsC cut p a0 ha0⟩,
        fun k => ?_⟩
      have hk := QPBXT.mem_choices_iff hf k
      simp only [List.mem_flatMap, List.mem_map] at hk
      obtain ⟨w, -, b, hb, hfk⟩ := hk
      show NPSlots (toL (f k).2)
      rw [← hfk]
      exact npSlots_labelingsC cut (cs k) b hb

/-! ## The physical split -/

/-- The seven components of `shellResidualBits`, on the same traversal and guide. -/
def shellParts {F : RuleFam} {γ : ℝ} (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) : Parts :=
  partsPass (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) (usubF (toL τ))
    (restrictGuide (physicalCells F γ L ω j i t (Y.cut L ω j i t)) (usubF (toL τ)) (toL τ)
      (gOpt3 (physicalCells F γ L ω j i t (Y.cut L ω j i t)) (plusRun F γ ω L)
        (QPT2RL.actRow F γ L ω) (fun _ _ => true) (CD.lo (key F γ ω L j i) + 1) (toL τ)))
    (toL τ) [] (CD.lo (key F γ ω L j i) + 1) (fun _ => false)

/-- **Exact split** of the residual numeric cost (milestone 1). -/
theorem shellResidualBits_split {F : RuleFam} {γ : ℝ} (Y : YRuleC F γ) (L : ℕ) (ω : Disorder)
    (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) :
    shellResidualBits Y L ω j i t τ = (shellParts Y L ω j i t τ).total :=
  cost_residualPass _ _ _ _ _ _ _ _ _

/-- The four components whose items are logs of cursor-relative distances. -/
def hardBits {F : RuleFam} {γ : ℝ} (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) : ℕ :=
  let p := shellParts Y L ω j i t τ
  p.anc + p.jmp + p.leaf + p.rot

/-- The three components paid by the proved physical estimates. -/
def easyBits {F : RuleFam} {γ : ℝ} (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) : ℕ :=
  let p := shellParts Y L ω j i t τ
  p.hdr + p.slot + p.mark

theorem shellResidualBits_eq_hard_easy {F : RuleFam} {γ : ℝ} (Y : YRuleC F γ) (L : ℕ)
    (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx)
    (τ : CLEx L) :
    shellResidualBits Y L ω j i t τ = hardBits Y L ω j i t τ + easyBits Y L ω j i t τ := by
  rw [shellResidualBits_split]
  simp only [Parts.total, hardBits, easyBits]
  omega

section Run
variable {P : DisorderLaw} {q : Par} {γ : ℝ} (hγ : (F3 P q).InRange γ)
local notation "F" => F3 P q
local notation "Yref" => YRuleF3CO (P := P) (q := q) γ
variable {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (F3 P q) γ ω L j).ord.idx}
    {t : ShellIx (St (F3 P q) γ ω L j).aIdx} (hf : CapFail (F3 P q) γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ ltsC (toLExpF3 (YRuleF3CO (P := P) (q := q) γ)) L ω j i t)

include hγ hf hτ in
/-- **Milestone 2 for three components**: headers, markers and retained slot ports
on every surviving capped F3 reference labelling. -/
theorem easyBits_le_grade :
    3 * (4 * easyBits Yref L ω j i t τ) ≤ 116227 * grade F γ ω L j i := by
  have ha : τ ∈ labelingsC (stdPlanC (YRuleC.cut Yref L ω j i t)) (texShellAtC F γ ω L j i t) :=
    (List.mem_filter.mp hτ).1
  have hnp := npSlots_labelingsC _ _ τ ha
  have hh := hdr_le_opsB (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    (usubF (toL τ)) (restrictGuide (physicalCells F γ L ω j i t (YRuleC.cut Yref L ω j i t))
      (usubF (toL τ)) (toL τ) (gOpt3 (physicalCells F γ L ω j i t (YRuleC.cut Yref L ω j i t))
        (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) (CD.lo (key F γ ω L j i) + 1)
        (toL τ))) (toL τ) [] (CD.lo (key F γ ω L j i) + 1) (fun _ => false)
  have hm := mark_le_opsB (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    (usubF (toL τ)) (restrictGuide (physicalCells F γ L ω j i t (YRuleC.cut Yref L ω j i t))
      (usubF (toL τ)) (toL τ) (gOpt3 (physicalCells F γ L ω j i t (YRuleC.cut Yref L ω j i t))
        (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) (CD.lo (key F γ ω L j i) + 1)
        (toL τ))) (toL τ) [] (CD.lo (key F γ ω L j i) + 1) (fun _ => false)
  have hs := slot_le_bitsB (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    (usubF (toL τ)) (restrictGuide (physicalCells F γ L ω j i t (YRuleC.cut Yref L ω j i t))
      (usubF (toL τ)) (toL τ) (gOpt3 (physicalCells F γ L ω j i t (YRuleC.cut Yref L ω j i t))
        (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) (CD.lo (key F γ ω L j i) + 1)
        (toL τ))) (toL τ) hnp [] (CD.lo (key F γ ω L j i) + 1) (fun _ => false)
    (CD.lo (key F γ ω L j i) + 1)
  have hb := QPBXRun.opsRun_F3O_K (P := P) (q := q) γ hγ (QPBXTCCresFin.spine_F3 hγ)
    (QPBXTCCresFin.coinc_F3 hγ _) (Ko := 151) le_rfl L ω j i t hf τ
    (show τ ∈ ltsC (toLExpC Yref) L ω j i t from hτ)
  have hn : 4 + QPBXFlow.opsB (toL τ) ≤ 151 * grade F γ ω L j i := by exact_mod_cast hb
  have hB := QPBXBitsInv.bitsRun_F3O (P := P) (q := q) γ hγ (Kb := 7217) le_rfl L ω j i t hf τ
    (show τ ∈ ltsC (toLExpC Yref) L ω j i t from hτ)
  have hN : QPBXFlow.bitsB (toL τ) (CD.lo (key F γ ω L j i) + 1) ≤ 7217 * grade F γ ω L j i := by
    exact_mod_cast hB
  simp only [easyBits, shellParts]
  omega

end Run

section Star
variable (P : DisorderLaw)
local notation "F" => F3 P QUConst.qStar
local notation "Yref" γ => YRuleF3CO (P := P) (q := QUConst.qStar) γ

/-- **The open residual of M5** after the exact split: word-anchor moves, connector
jumps, opaque leaves and rotation ports, in quarters of a bit per root grade. -/
def HardResidualBound (γ : ℝ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpF3 (Yref γ)) L ω j i t,
      4 * hardBits (Yref γ) L ω j i t τ ≤ 122716 * grade F γ ω L j i

/-- **Milestone 3 (conditional)**: the hard residual gives `ShellResidualBitsBound`. -/
theorem shellResidual_of_hard {γ : ℝ} (hγ : (F).InRange γ) (hh : HardResidualBound P γ) :
    ShellResidualBitsBound P γ := by
  intro L ω j i t hf τ hτ
  have he := easyBits_le_grade (P := P) (q := QUConst.qStar) (i := i) (t := t) hγ hf hτ
  have h := hh L ω j i t hf τ hτ
  rw [shellResidualBits_eq_hard_easy]
  omega

/-- **The M5-reduced QA theorem**: `ShellResidualBitsBound` replaced by `HardResidualBound`. -/
theorem qaStatement_spineI_of_hard (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (he : ∀ γ, (F).InRange γ → EarlyOverlapBound P QUConst.qStar γ)
    (hb : ∀ γ, (F).InRange γ → HardResidualBound P γ)
    (hw : ∀ γ, (F).InRange γ → LabelBound P QUConst.qStar γ 35000)
    (hCls : ∀ γ, (F).InRange γ → ClsInputsW P γ (geoI F γ (ι γ)))
    (hI : ∀ γ, (F).InRange γ → YInertR F γ (cutYO F γ (2 / 3)) (geoI F γ (ι γ)))
    (hGeo : ∀ γ (hγ : (F).InRange γ), GeoOpenR P (geoI F γ (ι γ)) hγ (ledSp P γ))
    (hD : DanFieldsQ P) : ImbrieModel.QAStatement P :=
  qaStatement_spineI_of_shellResidual P ι he (fun γ hγ => shellResidual_of_hard P hγ (hb γ hγ))
    hw hCls hI hGeo hD

end Star
end QRM5
